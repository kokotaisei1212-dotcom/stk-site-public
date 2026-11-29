# SPDX-License-Identifier: MIT · Copyright (c) 2026 Taisei Izawa (井澤大成)
"""STK: each action your AI finishes, counted from outside, one by one. https://stk-evidence.com/docs

    import stk
    stk.count("refund_decision", order="A-1001")   # after your AI finished the action: "counted", "queued" or "not_counted"

unit: the name of what your company already counts (refund_decision): lowercase letters, digits, _ and ., at most 64,
starting with a letter. The row is the unit and whatever else you give count() (any fields). STK receives the unit, the
seal (SHA-256 of 32 random bytes followed by the row's text) and the time this file recorded the action (recorded_ms):
nothing else. The row and the random bytes stay here. STK compares nothing: it counts the seal (once a day, UTC) and
signs a receipt. Each counted action of a live key is billed; a test key's never.

Each answer is kept as one JSON line in ROWS_DIR/<day>.jsonl (by default ./stk-rows, or STK_ROWS_DIR) before count()
returns: the row, the random bytes, STK's receipt and signature. Or give ON_ROW a function and it gets each line instead
(a place with no files you keep). If the folder cannot be written, or ON_ROW raises, the line goes to standard output.
Lose them and nobody can give them back: STK never had them. Check them: stk_verify.py.

count() returns:
  "counted"      STK signed the receipt (kept as a line).
  "queued"       STK not reached within 3 seconds (no answer, an error, a 503 or a 429): the seal waits in a queue, kept
                 as a queued line, and is sent again every QUEUE_RETRY seconds, also after a restart, until STK answers.
                 It goes with STK's grant when one held at the time it was recorded: each answer of STK's brings a grant,
                 signed, for this account, for 1 hour (never past the next April 15 or October 15, 00:00 UTC), kept in the
                 rows folder (a grant line, at most every 5 minutes). Without a grant STK takes a seal recorded more than a
                 minute before only when it counted it already; refused, it is a not_signed line.
  "not_counted"  STK answered and signed nothing (a debit refused for good, no bank account, no published key, a test
                 key's day limit), refused the call, the unit is not one, or QUEUE_MAX seals already wait: a not_signed
                 line when a seal was made.
A receipt has two times: recorded_ms (this file's record, your claim) and time_ms (when STK signed, what STK attests).
STK's own trouble never reaches your code as an error: count() never raises.

Try it, sending nothing: python3 stk.py <unit>   (prints the row and the seal count() would send)
Python 3.8 or later, nothing to install."""
import hashlib, json, os, re, secrets, sys, threading, time, urllib.error, urllib.request

KEY = os.environ.get("STK_KEY", "")   # your key, from the environment (STK_KEY): the test key first, the live key when you go live
API = os.environ.get("STK_API", "https://api.stk-evidence.com")
TIMEOUT = 3.0                                # seconds count() waits for STK (STK bills nothing it took longer for, unless a grant held)
QUEUE_MAX = 10000      # seals waiting for STK at most; past it, "not_counted"
QUEUE_RETRY = 5        # seconds between tries to send the queue
GRANT_SAVE = 300       # seconds between grant lines kept in the rows folder
ROWS_DIR = os.environ.get("STK_ROWS_DIR", "stk-rows")
ON_ROW = None          # or a function(line: dict): each line, for your own store
_lock = threading.Lock()
_grant = {}                               # the last grant: g, sig, and until (this process's monotonic clock)
_queue = {}                               # seal -> its queued line, waiting for STK; in the order recorded
_inflight = set()                         # seals whose first call has not ended: the sender leaves them to it
_saved = {"read": False, "grant_at": None}   # read back from the rows folder once; when a grant line was last kept
_kids = {"day": None, "set": set()}       # the public keys kept in today's file
_clock = {"offset": 0}                    # ms to add to this machine's clock, if it is more than 30 s from STK's
_sender = {"on": False}
_UNIT = re.compile(r"^[a-z][a-z0-9_.]{0,63}$")


def _js_number(x):
    """A float as JavaScript writes it (Number::toString), so stk.py and stk.mjs write the same row."""
    if x == 0:
        return "0"
    if x == int(x) and abs(x) < 1e21:
        return str(int(x))
    m = re.fullmatch(r"(-?)(\d+)(?:\.(\d+))?(?:e([+-]\d+))?", repr(x))
    sign, ip, fp, ex = m.group(1), m.group(2), m.group(3) or "", int(m.group(4) or 0)
    lead = len(ip + fp) - len((ip + fp).lstrip("0"))
    d = (ip + fp).lstrip("0").rstrip("0")
    k, n = len(d), len(ip) + ex - lead
    if k <= n <= 21:
        out = d + "0" * (n - k)
    elif 0 < n <= 21:
        out = d[:n] + "." + d[n:]
    elif -6 < n <= 0:
        out = "0." + "0" * (-n) + d
    else:
        e = n - 1
        out = d[0] + ("." + d[1:] if k > 1 else "") + "e" + ("+" if e >= 0 else "-") + str(abs(e))
    return sign + out


def _str(v):
    t = json.dumps(v, ensure_ascii=False)
    return re.sub("[\ud800-\udfff]", lambda m: "\\u%04x" % ord(m.group()), t)   # a lone surrogate, as JavaScript writes it


def row_text(v):
    """The row as text, one way only, the same in stk.py and stk.mjs: keys sorted by code point, no spaces, Unicode as
    it is, numbers as JavaScript writes them, NaN and infinities as null. Its bytes are what is sealed."""
    if v is None or (isinstance(v, float) and (v != v or v in (float("inf"), float("-inf")))):
        return "null"
    if v is True or v is False:
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, float):
        return _js_number(v)
    if isinstance(v, str):
        return _str(v)
    if isinstance(v, dict):
        return "{" + ",".join(_str(str(k)) + ":" + row_text(v[k]) for k in sorted(v, key=str)) + "}"
    if isinstance(v, (list, tuple)):
        return "[" + ",".join(row_text(x) for x in v) + "]"
    raise TypeError("a row holds text, numbers, true, false, null, lists and objects only")


def seal_of(nonce: bytes, row_text: str) -> str:
    return hashlib.sha256(nonce + row_text.encode("utf-8")).hexdigest()


def _today():
    return time.strftime("%Y-%m-%d", time.gmtime(time.time()))


def _days():
    return (time.strftime("%Y-%m-%d", time.gmtime(time.time() - 86400)), _today())


def _http(method, path, body=None, key=True, timeout=10):
    req = urllib.request.Request(API + path, method=method, data=None if body is None else json.dumps(body).encode(),
                                 headers=dict({"Content-Type": "application/json", "User-Agent": "stk.py"}, **({"X-STK-Key": KEY} if key else {})))
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


def _busy(e):
    """STK not reached, or busy: try again. A refusal (4xx but 408 and 429) is STK's answer."""
    return not isinstance(e, urllib.error.HTTPError) or e.code >= 500 or e.code in (408, 429)


def _now_ms():
    return int(time.time() * 1000) + _clock["offset"]


def _write(line):
    """One line, appended whole (servers sharing the file never mix lines); ON_ROW's instead. Never raises."""
    text = json.dumps(line, ensure_ascii=False, separators=(",", ":"))
    if ON_ROW is not None:
        try:
            ON_ROW(line)
            return
        except Exception:
            print(text, file=sys.stdout, flush=True)
            return
    try:
        os.makedirs(ROWS_DIR, exist_ok=True)
        fd = os.open(os.path.join(ROWS_DIR, _today() + ".jsonl"), os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
        try:
            data = (text + "\n").encode("utf-8")
            if os.write(fd, data) != len(data):
                raise OSError("short write")
        finally:
            os.close(fd)
    except OSError:
        print(text, file=sys.stdout, flush=True)


def _grant_now():
    """The grant that holds now, or None."""
    with _lock:
        g = dict(_grant) if _grant else None
    return g if g and time.monotonic() < g["until"] else None


def _keep_grant(a):
    g, sig = a.get("grant"), a.get("grant_sig")
    if not (g and sig):
        return
    with _lock:
        _grant.update(g=g, sig=sig, until=time.monotonic() + (g["expires_ms"] - g["issued_ms"]) / 1000)
        at = _saved["grant_at"]
        due = ON_ROW is None and (at is None or time.monotonic() - at >= GRANT_SAVE)
        if due:
            _saved["grant_at"] = time.monotonic()
    if due:
        _write({"grant": {"g": g, "sig": sig}})      # read back after a restart


def _learn_clock(a):
    try:
        diff = a["receipt"]["time_ms"] - time.time() * 1000
        _clock["offset"] = int(diff) if abs(diff) > 30000 else 0
    except Exception:
        pass


def _read_saved():
    """Once, at the first count() or flush(): from today's and yesterday's files, the last grant line, if it still holds
    by this machine's clock, and the queued lines with no receipt or not_signed line of their seal (sent again)."""
    with _lock:
        if _saved["read"] or ON_ROW is not None:
            return
        _saved["read"] = True
    last, waiting, gone = None, {}, set()
    for d in _days():
        try:
            with open(os.path.join(ROWS_DIR, d + ".jsonl"), encoding="utf-8") as f:
                for text in f:
                    try:
                        line = json.loads(text)
                    except Exception:
                        continue
                    if isinstance(line.get("grant"), dict) and set(line["grant"]) == {"g", "sig"}:
                        last = line["grant"]
                    elif isinstance(line.get("queued"), dict):
                        waiting[line["queued"]["seal"]] = line["queued"]
                    elif isinstance(line.get("receipt"), dict):
                        gone.add(line["receipt"].get("seal"))
                    elif isinstance(line.get("not_signed"), dict):
                        gone.add(line["not_signed"].get("seal"))
        except OSError:
            pass
    now = _now_ms()
    with _lock:
        try:
            g = last["g"] if last else None
            if g and not _grant and g["issued_ms"] - 30000 <= now < g["expires_ms"]:
                _grant.update(g=g, sig=last["sig"], until=time.monotonic() + (g["expires_ms"] - now) / 1000)
        except Exception:
            pass
        for seal, q in waiting.items():
            if seal not in gone:
                _queue.setdefault(seal, q)
    _start_sender()


def count(unit, **fields):
    """"counted", "queued" or "not_counted" (see the top of this file). Never raises."""
    try:
        unit = unit.strip().lower() if isinstance(unit, str) else unit      # " Refund_Decision " is refund_decision
        if not (isinstance(unit, str) and _UNIT.match(unit)):
            return "not_counted"              # not a unit: nothing is sent, nothing is billed
        text = row_text(dict(fields, unit=unit))
        _read_saved()
    except Exception:
        return "not_counted"
    nonce = secrets.token_bytes(32)
    seal = seal_of(nonce, text)
    q = {"row": text, "nonce": nonce.hex(), "seal": seal, "recorded_ms": _now_ms(), "unit": unit}
    got, ready = {}, threading.Event()
    with _lock:
        _inflight.add(seal)

    def work():
        try:
            _first(q, got)
        except Exception:
            _end(q, got, "away")
        finally:
            ready.set()
    threading.Thread(target=work, daemon=True).start()
    if ready.wait(TIMEOUT) and got.get("r") != "away":
        return got["r"]
    return _to_queue(q, got)


def _end(q, got, r):
    """The first call ended: its result, set with the seal out of flight, at once."""
    with _lock:
        got.setdefault("r", r)
        _inflight.discard(q["seal"])


def _first(q, got):
    """The first call: "counted", "not_counted", or "away" (not reached). An answer that comes after count() returned is
    kept all the same, and takes the seal out of the queue."""
    body = {"unit": q["unit"], "seal": q["seal"], "recorded_ms": q["recorded_ms"]}
    try:
        try:
            a = _http("POST", "/v1/count", body)
        except urllib.error.HTTPError as e:   # this machine's clock is more than a minute from STK's: STK's, then once again
            if e.code != 422 or not e.headers.get("X-STK-Time-Ms"):
                raise
            _clock["offset"] = int(e.headers["X-STK-Time-Ms"]) - int(time.time() * 1000)
            q["recorded_ms"] = body["recorded_ms"] = _now_ms()
            a = _http("POST", "/v1/count", body)
    except Exception as e:
        if _busy(e):
            return _end(q, got, "away")
        with _lock:
            _queue.pop(q["seal"], None)
        _write({"not_signed": {"seal": q["seal"], "recorded_ms": q["recorded_ms"], "why": "STK refused it: " + str(getattr(e, "code", ""))}})
        return _end(q, got, "not_counted")
    _keep_grant(a)
    _learn_clock(a)
    _answered(q, a)
    _end(q, got, "counted" if a.get("sig") else "not_counted")


def _answered(q, a):
    """STK's answer to a seal: a signed line, or a not_signed line; out of the queue."""
    with _lock:
        was = _queue.pop(q["seal"], None)
    if a.get("sig"):
        line = {"row": q["row"], "nonce": q["nonce"], "receipt": a["receipt"], "sig": a["sig"]}
        if was is not None:
            line["from_queue"] = True
        _write(line)
        _save_key(a["receipt"]["kid"])
    else:
        _write({"not_signed": {"seal": q["seal"], "recorded_ms": q["recorded_ms"], "why": a.get("not_signed") or "STK did not sign it"}})


def _to_queue(q, got):
    """No answer in time, or STK not reached: queued, with the grant if one holds, kept before count() returns. A first
    call that ended meanwhile with an answer is that answer."""
    g = _grant_now()
    line = dict(q, grant=g["g"], grant_sig=g["sig"]) if g else dict(q)
    with _lock:
        ended = q["seal"] not in _inflight
        if ended and got.get("r") != "away":
            return got["r"]
        if len(_queue) >= QUEUE_MAX:
            full = True
        else:
            full = False
            _queue[q["seal"]] = line
    if full:
        if ended:                             # not reached, nothing in flight: never sent
            _write({"not_signed": {"seal": q["seal"], "recorded_ms": q["recorded_ms"], "why": "the queue is full: not sent"}})
        return "not_counted"                  # still in flight: its answer, if it comes, is kept
    _write({"queued": line})
    _start_sender()
    return "queued"


def _start_sender():
    with _lock:
        if _sender["on"] or not _queue:
            return
        _sender["on"] = True
    threading.Thread(target=_send_queue, daemon=True).start()


def _send_queue():
    """The queued seals, in the order recorded, as soon as STK answers: each signed one an ordinary line (from_queue:
    true), its receipt with both times; one STK refuses, a not_signed line."""
    try:
        while True:
            with _lock:
                todo = [(s, x) for s, x in _queue.items() if s not in _inflight]
                if not _queue:
                    return
            if not todo:                      # only seals whose first call has not ended: it decides
                time.sleep(0.05); continue
            seal, x = todo[0]
            body = {"unit": x["unit"], "seal": seal, "recorded_ms": x["recorded_ms"]}
            if x.get("grant"):
                body.update(grant=x["grant"], grant_sig=x["grant_sig"])
            try:
                a = _http("POST", "/v1/count", body)
            except Exception as e:
                if _busy(e):
                    time.sleep(QUEUE_RETRY); continue
                _write({"not_signed": {"seal": seal, "recorded_ms": x["recorded_ms"], "why": "STK refused it: " + str(e.code)}})
                with _lock:
                    _queue.pop(seal, None)
                continue
            _keep_grant(a)
            _answered(x, a)
    finally:
        with _lock:
            _sender["on"] = False
        if _queue:
            _start_sender()


def flush(timeout=30):
    """Waits until the queue is empty or timeout seconds pass: True when empty. Call it before a process ends."""
    try:
        _read_saved()
    except Exception:
        pass
    _start_sender()
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        with _lock:
            if not _queue:
                return True
        time.sleep(0.05)
    return False


def _save_key(kid):
    """The public key of a receipt's kid, the first time this file sees it today: kept with the lines, so they can be
    checked with nothing of STK running (stk_verify.py --from-file)."""
    d = _today()
    with _lock:
        first = _kids["day"] != d
        if first:
            _kids["day"], _kids["set"] = d, set()
    if first and ON_ROW is None:
        try:
            with open(os.path.join(ROWS_DIR, d + ".jsonl"), encoding="utf-8") as f:
                for text in f:
                    if '"key"' in text:
                        try:
                            _kids["set"].add(json.loads(text)["key"]["kid"])
                        except Exception:
                            pass
        except OSError:
            pass
    with _lock:
        if kid in _kids["set"]:
            return
        _kids["set"].add(kid)
    try:
        k = _http("GET", "/v1/rules?keys=1&kid=" + kid, key=False)["keys"]
        if k:
            _write({"key": k[0]})
    except Exception:
        with _lock:
            _kids["set"].discard(kid)


if __name__ == "__main__":
    if len(sys.argv) < 2 or not _UNIT.match(sys.argv[1].strip().lower()):
        sys.exit("python3 stk.py <unit>   (prints the row and the seal count() would send; sends nothing, bills nothing)")
    t = row_text({"unit": sys.argv[1].strip().lower()})
    print("row:", t)
    print("seal:", seal_of(secrets.token_bytes(32), t), "(sends nothing)")
