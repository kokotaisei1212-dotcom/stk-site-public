# SPDX-License-Identifier: MIT · Copyright (c) 2026 Taisei Izawa (井澤大成)
"""Is this receipt STK's?

    python3 stk_verify.py <file.jsonl> [keys.json]
    python3 stk_verify.py --from-file <file.jsonl>      (nothing of STK needed: the public keys the file kept)
    python3 stk_verify.py --receipt <receipt.json> [keys.json]
        (a receipt and its signature only, no row and no random bytes: {"receipt": {...}, "sig": "..."}. It tells whether
        STK signed this seal, for this unit, at this time. It cannot tell what the row held. With keys.json, a copy of STK's
        public keys, nothing goes over the network.)

Needs: pip install cryptography

A line of the file, as stk.py or stk.mjs keeps it:

    {"row": "<your row, as the text that was sealed>", "nonce": "<the 32 random bytes, 64 hex>",
     "receipt": {"v", "seal", "time_ms", "recorded_ms", "unit", "account", "which_key", "kid"}, "sig": "<base64>"}

A receipt has two times: recorded_ms, when the library recorded the action (the company's own claim), and time_ms, when
STK signed (what STK attests). They are the same moment unless the seal waited in the library's queue while STK could not
be reached; then both are shown.

Each line is checked alone, three things, no secret needed:

    1. The seal.         SHA-256 of the 32 random bytes followed by the row's text is the receipt's seal.
                         A row changed after it was sealed does not match.
    2. The signature.    The public key of the receipt's kid (STK's, not made invalid) checks the signature over
                         ["stk-count", the receipt's values in the order above], as JSON with no spaces.
    3. The unit.         The row's unit is the receipt's.

Public keys: https://api.stk-evidence.com/v1/rules?keys=1 (or keys.json). Other lines in the file (a public key, a grant,
queued, not_signed, and the kinds libraries before 2026-11-28 kept) are not answers and are skipped.

A receipt of POST /v1/ask (versions 1 and 2) or of POST /v1/check (version 3), before 2026-11-28, is checked for its seal
and its signature only: those calls are frozen (stk-notes frozen-2026-11-28)."""
import base64, hashlib, json, sys, urllib.request
from functools import lru_cache

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

RECEIPT = ("v", "seal", "time_ms", "recorded_ms", "unit", "account", "which_key", "kid")                  # POST /v1/count
CHECK3 = ("v", "seal", "time_ms", "recorded_ms", "declaration", "unit", "value", "in_range", "account", "which_key", "kid")   # POST /v1/check, 2026-11-28
ASK1 = ("v", "seal", "time_ms", "rule_version", "account", "which_key", "kid")                     # POST /v1/ask, until 2026-11-28
ASK2 = ("v", "seal", "time_ms", "recorded_ms", "rule_version", "account", "which_key", "kid")
NOT_ANSWERS = {
    "key": "a public key saved (not an answer)",
    "grant": "a grant from STK's last answer, kept for a restart (not an answer)",
    "queued": "a seal waiting for STK (its signed line follows when STK signs it)",
    "not_signed": "a seal STK did not sign (not an answer, not billed)",
    "declaration": "a version of a declaration a library of 2026-11-28 used, kept (not an answer)",
    "rules": "the rules a library before 2026-11-28 applied (not an answer)",
    "joined": "a person joined, told to STK by a library before stage 5 (a count, not an answer)",
    "not_listed": "an intent a library before 2026-11-28 kept for its own count (not an answer)",
    "not_told": "a person joining STK refused to be told of, by a library before stage 5 (not an answer)",
    "to_tell": "a person joining a library before stage 5 could not tell STK yet (not an answer)",
    "dequeued": "a queued seal taken off by a library before stage 5 (not an answer)",
}


def fields(rc):
    """The receipt's fields in the order STK signs them, by its version."""
    return {4: RECEIPT, 3: CHECK3, 2: ASK2}.get(rc.get("v"), ASK1)


def body(rc):
    vals = [rc[f] for f in fields(rc)]
    head = {4: ["stk-count"], 3: ["stk-check"]}.get(rc.get("v"), [])
    return _json(head + vals)


def _utc(ms):
    import datetime
    return datetime.datetime.fromtimestamp(ms / 1000, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S.%f")[:-3] + " UTC"


def times(rc):
    """The two times of a receipt, said as they are: what STK attests and what the library recorded."""
    if not isinstance(rc.get("recorded_ms"), int):
        return "signed by STK at " + _utc(rc["time_ms"])
    gap = rc["time_ms"] - rc["recorded_ms"]
    out = "signed by STK at " + _utc(rc["time_ms"]) + "; recorded by the library at " + _utc(rc["recorded_ms"]) + " (the company's claim)"
    if gap >= 1000:
        out += f"; recorded {gap / 1000:.1f} s before STK signed: it waited in the library's queue"
    elif gap <= -1000:
        out += f"; recorded {-gap / 1000:.1f} s after STK signed, by the library's clock"
    return out


# ---- signatures ---------------------------------------------------------------------------------------------------------
@lru_cache(maxsize=4096)
def _public_key(b64):
    return Ed25519PublicKey.from_public_bytes(base64.b64decode(b64))


def _ok(public_key_b64, sig, data):
    try:
        _public_key(public_key_b64).verify(base64.b64decode(sig), data)
        return True
    except Exception:
        return False


def _json(values):
    return json.dumps(values, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


# ---- one line -------------------------------------------------------------------------------------------------------------
def check(line, keys):
    """"STK's", or why not. keys: {kid: public key}."""
    for kind, what in NOT_ANSWERS.items():
        if kind in line:
            return what
    try:
        row_text, nonce, rc, sig = line["row"], bytes.fromhex(line["nonce"]), line["receipt"], line["sig"]
        row = json.loads(row_text)
    except Exception:
        return "NOT STK's: not a line as stk.py keeps it"
    # 1. the seal
    if hashlib.sha256(nonce + row_text.encode("utf-8")).hexdigest() != rc.get("seal"):
        return "NOT STK's: the row does not match its seal (changed after it was sealed)"
    # 2. the signature
    k = keys.get(rc.get("kid"))
    if not k:
        return "NOT STK's: not STK's key"
    if k.get("invalid"):
        return "NOT STK's: its key was made invalid on " + k["invalid"]
    if set(rc) != set(fields(rc)) or not _ok(k["public_key"], sig, body(rc)):
        return "NOT STK's: the receipt or its signature was changed"
    late = isinstance(rc.get("recorded_ms"), int) and abs(rc["time_ms"] - rc["recorded_ms"]) >= 1000
    tail = "; " + times(rc) if late else ""
    if rc.get("v") == 3:
        return "STK's seal and signature, of POST /v1/check (frozen 2026-11-28; its range is not read by this file)" + tail
    if rc.get("v") != 4:
        return "STK's seal and signature, of POST /v1/ask (the rules frozen 2026-11-28 are not read by this file)" + tail
    # 3. the unit
    if not isinstance(row, dict) or row.get("unit") != rc["unit"]:
        return "NOT STK's: the row's unit is not the receipt's"
    if rc.get("which_key") != "live":
        return "STK's, of a test key: counted, never billed" + tail
    return "STK's" + tail


# ---- the command ------------------------------------------------------------------------------------------------------------
def _load(arg, path):
    if arg:
        return json.load(open(arg))
    req = urllib.request.Request("https://api.stk-evidence.com" + path, headers={"User-Agent": "stk-verify"})
    return json.load(urllib.request.urlopen(req, timeout=20))


def check_receipt(receipt, sig, keys):
    """A receipt and its signature, without the row: "STK signed ..." or why not. Says nothing else of the row."""
    k = keys.get((receipt or {}).get("kid"))
    if not k:
        return "NOT STK's: not STK's key"
    if k.get("invalid"):
        return "NOT STK's: its key was made invalid on " + k["invalid"]
    if set(receipt) != set(fields(receipt)) or not _ok(k["public_key"], sig, body(receipt)):
        return "NOT STK's: the receipt or its signature was changed"
    if receipt.get("v") == 4:
        return (f"STK signed the seal {receipt['seal']}, unit {receipt['unit']}, for the account {receipt['account']} "
                f"({receipt['which_key']} key): {times(receipt)}. What the row held cannot be told from a receipt.")
    if receipt.get("v") == 3:
        return (f"STK signed the seal {receipt['seal']} for the version {receipt['declaration']} of a declaration (POST /v1/check, "
                f"frozen 2026-11-28), for the account {receipt['account']} ({receipt['which_key']} key): {times(receipt)}.")
    return (f"STK signed the seal {receipt['seal']} under the rules of version {receipt['rule_version']}, for the account "
                f"{receipt['account']} ({receipt['which_key']} key): {times(receipt)}. What the row was cannot be told from a receipt.")


def main(argv):
    a = argv + [None, None]
    if a[1] == "--receipt":
        x = json.load(open(a[2], encoding="utf-8"))
        keys = {k["kid"]: k for k in _load(a[3], "/v1/rules?keys=1")["keys"]}
        r = check_receipt(x.get("receipt"), x.get("sig"), keys)
        print(r)
        return 1 if r.startswith("NOT") else 0
    if a[1] == "--from-file":
        del a[1]
        keys = {x["key"]["kid"]: x["key"] for x in (json.loads(t) for t in open(a[1], encoding="utf-8") if t.strip()) if "key" in x}
    else:
        keys = {k["kid"]: k for k in _load(a[2], "/v1/rules?keys=1")["keys"]}
    bad = 0
    for n, text in enumerate(open(a[1], encoding="utf-8"), 1):
        if not text.strip():
            continue
        line = json.loads(text)
        if any(k in line for k in NOT_ANSWERS):
            continue
        r = check(line, keys)
        bad += r.startswith("NOT")
        print(n, r)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
