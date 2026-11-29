// SPDX-License-Identifier: MIT · Copyright (c) 2026 Taisei Izawa (井澤大成)
// STK: each action your AI finishes, counted from outside, one by one. https://stk-evidence.com/docs
//
//   import { count } from "./stk.mjs";
//   await count("refund_decision", { order: "A-1001" });   // after your AI finished the action: "counted", "queued" or "not_counted"
//
// unit: the name of what your company already counts (refund_decision): lowercase letters, digits, _ and ., at most 64,
// starting with a letter. The row is the unit and any fields you give in the second argument. STK receives the unit, the
// seal (SHA-256 of 32 random bytes followed by the row's text) and the time this file recorded the action (recorded_ms):
// nothing else. The row and the random bytes stay here. STK compares nothing: it counts the seal (once a day, UTC) and
// signs a receipt. Each counted action of a live key is billed; a test key's never.
// Each answer is one JSON line in rowsDir/<day>.jsonl (by default ./stk-rows, or STK_ROWS_DIR), kept before count()
// resolves, or given to setOnRow(fn) for your own store; if the folder cannot be written, or your function throws, the
// line goes to standard output. Check them: stk_verify.py.
// count() resolves to:
//   "counted"      STK signed the receipt (kept as a line).
//   "queued"       STK not reached within 3 seconds (no answer, an error, a 503 or a 429): the seal waits in a queue, kept as
//                  a queued line, sent again every queueRetry ms, also after a restart, until STK answers. It goes with STK's
//                  grant when one held at the time it was recorded: each answer brings a grant, signed, for this account,
//                  for 1 hour (never past the next April 15 or October 15, 00:00 UTC), kept in the rows folder (a grant line,
//                  at most every 5 minutes). Without a grant STK takes a seal recorded more than a minute before only when it
//                  counted it already; refused, it is a not_signed line.
//   "not_counted"  STK answered and signed nothing (a debit refused for good, no bank account, no published key, a test
//                  key's day limit), refused the call, the unit is not one, or queueMax seals already wait.
// A receipt has two times: recorded_ms (this file's record, your claim) and time_ms (when STK signed, what STK attests).
// STK's own trouble never reaches your code as an error: count() never throws.
// Try it, sending nothing: node stk.mjs <unit>   (prints the row and the seal count() would send)
// Node 18 or later, nothing to install.
import { createHash, randomBytes } from "node:crypto";
import { appendFile, mkdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
export const config = {
  key: (typeof process !== "undefined" && process.env && process.env.STK_KEY) || "",   // your key, from the environment (STK_KEY): the test key first, the live key when you go live
  api: process.env.STK_API || "https://api.stk-evidence.com",
  timeout: 3000,          // ms count() waits for STK (STK bills nothing it took longer for, unless a grant held)
  rowsDir: process.env.STK_ROWS_DIR || "stk-rows",
  onRow: null,            // or a function(line): each line, for your own store
  queueMax: 10000,        // seals waiting for STK at most; past it, "not_counted"
  queueRetry: 5000,       // ms between tries to send the queue
};
const GRANT_SAVE = 300000;   // ms between grant lines kept in the rows folder
const busy = (st) => st === undefined || st >= 500 || st === 408 || st === 429;   // STK not reached, or busy: try again
const UNIT = /^[a-z][a-z0-9_.]{0,63}$/;
const queue = new Map();     // seal -> its queued line, waiting for STK; in the order recorded
const inflight = new Set();  // seals whose first call has not ended: the sender leaves them to it
const saved = { read: null, grantAt: null };
const kids = { day: null, set: new Set() };
let grant = null;            // the last grant: g, sig, until (performance.now())
let offset = 0;              // ms to add to this machine's clock when it is more than 30 s from STK's
let sending = false;
const nowMs = () => Date.now() + offset;
const today = () => new Date(Date.now()).toISOString().slice(0, 10);
const days = () => [new Date(Date.now() - 86400000).toISOString().slice(0, 10), today()];
export function setOnRow(fn) { config.onRow = fn; }

async function http(method, path, body, key = true, ms = 10000) {
  const headers = { "Content-Type": "application/json", "User-Agent": "stk.mjs" };
  if (key) headers["X-STK-Key"] = config.key;
  const r = await fetch(config.api + path, { method, headers, body: body === undefined ? undefined : JSON.stringify(body),
    signal: AbortSignal.timeout(ms) });
  if (!r.ok) { const e = new Error(String(r.status)); e.status = r.status; e.headers = r.headers; throw e; }
  return r.json();
}

async function write(line) {   // never throws
  const text = JSON.stringify(line);
  if (config.onRow) {
    try { await config.onRow(line); } catch { process.stdout.write(text + "\n"); }
    return;
  }
  try {
    await mkdir(config.rowsDir, { recursive: true });
    await appendFile(join(config.rowsDir, today() + ".jsonl"), text + "\n");
  } catch { process.stdout.write(text + "\n"); }
}

const byCodePoint = (a, b) => {   // as Python sorts text: by code point, not by UTF-16 unit
  const x = [...a], y = [...b];
  for (let i = 0; i < Math.min(x.length, y.length); i++) { const d = x[i].codePointAt(0) - y[i].codePointAt(0); if (d) return d; }
  return x.length - y.length;
};

// The row as text, one way only, the same in stk.py and stk.mjs: keys sorted by code point, no spaces, Unicode as it
// is, numbers as JavaScript writes them, NaN and infinities as null. Its bytes are what is sealed.
export function rowText(v) {
  if (v === null || v === undefined) return "null";
  if (typeof v === "boolean") return v ? "true" : "false";
  if (typeof v === "number") return Number.isFinite(v) ? JSON.stringify(v) : "null";
  if (typeof v === "string") return JSON.stringify(v);
  if (Array.isArray(v)) return "[" + v.map((x) => (typeof x === "function" ? "null" : rowText(x))).join(",") + "]";
  if (typeof v === "object") {
    if (typeof v.toJSON === "function") return rowText(v.toJSON());
    const ks = Object.keys(v).filter((k) => v[k] !== undefined && typeof v[k] !== "function").sort(byCodePoint);
    return "{" + ks.map((k) => JSON.stringify(k) + ":" + rowText(v[k])).join(",") + "}";
  }
  throw new TypeError("a row holds text, numbers, true, false, null, lists and objects only");
}

export const sealOf = (nonce, rowText) => createHash("sha256").update(Buffer.concat([nonce, Buffer.from(rowText, "utf8")])).digest("hex");

const grantNow = () => (grant && performance.now() < grant.until ? grant : null);

async function keepGrant(a) {
  if (!(a && a.grant && a.grant_sig)) return;
  grant = { g: a.grant, sig: a.grant_sig, until: performance.now() + (a.grant.expires_ms - a.grant.issued_ms) };
  if (!config.onRow && (saved.grantAt === null || performance.now() - saved.grantAt >= GRANT_SAVE)) {
    saved.grantAt = performance.now();
    await write({ grant: { g: a.grant, sig: a.grant_sig } });   // read back after a restart
  }
}

const learnClock = (a) => { if (a && a.receipt) { const d = a.receipt.time_ms - Date.now(); offset = Math.abs(d) > 30000 ? d : 0; } };

// Once, at the first count() or flush(): from today's and yesterday's files, the last grant line, if it still holds by this
// machine's clock, and the queued lines with no receipt or not_signed line of their seal (sent again).
function readSaved() {
  if (config.onRow) return Promise.resolve();
  if (!saved.read) saved.read = (async () => {
    let last = null; const waiting = new Map(), gone = new Set();
    for (const d of days()) {
      let text = "";
      try { text = await readFile(join(config.rowsDir, d + ".jsonl"), "utf8"); } catch { continue; }
      for (const t of text.split("\n")) {
        try {
          const l = JSON.parse(t);
          if (l.grant && l.grant.g && l.grant.sig && Object.keys(l.grant).length === 2) last = l.grant;
          else if (l.queued && l.queued.seal) waiting.set(l.queued.seal, l.queued);
          else if (l.receipt) gone.add(l.receipt.seal);
          else if (l.not_signed) gone.add(l.not_signed.seal);
        } catch {}
      }
    }
    const now = nowMs();
    if (last && !grant && last.g.issued_ms - 30000 <= now && now < last.g.expires_ms)
      grant = { g: last.g, sig: last.sig, until: performance.now() + (last.g.expires_ms - now) };
    for (const [s, q] of waiting) if (!gone.has(s) && !queue.has(s)) queue.set(s, q);
    startSender();
  })().catch(() => {});
  return saved.read;
}

// "counted", "queued" or "not_counted" (see the top of this file). Never throws.
export async function count(unit, fields = {}) {
  let q;
  try {
    if (typeof unit === "string") unit = unit.trim().toLowerCase();   // " Refund_Decision " is refund_decision
    if (typeof unit !== "string" || !UNIT.test(unit)) return "not_counted";   // not a unit: nothing is sent, nothing is billed
    const text = rowText({ ...(fields || {}), unit });
    await readSaved();
    const nonce = randomBytes(32);
    q = { row: text, nonce: nonce.toString("hex"), seal: sealOf(nonce, text), recorded_ms: nowMs(), unit };
  } catch { return "not_counted"; }
  const got = {};
  inflight.add(q.seal);
  const first = firstCall(q, got).catch(() => end(q, got, "away"));
  let timer;
  const late = new Promise((r) => { timer = setTimeout(() => r("late"), config.timeout); });
  await Promise.race([first, late]);
  clearTimeout(timer);
  if (got.r !== undefined && got.r !== "away") return got.r;
  return toQueue(q, got);
}

function end(q, got, r) { if (got.r === undefined) got.r = r; inflight.delete(q.seal); }

async function firstCall(q, got) {
  const body = { unit: q.unit, seal: q.seal, recorded_ms: q.recorded_ms };
  let a;
  try {
    try { a = await http("POST", "/v1/count", body); }
    catch (e) {                                              // this machine's clock is more than a minute from STK's: STK's, then once again
      if (e.status !== 422 || !e.headers || !e.headers.get("x-stk-time-ms")) throw e;
      offset = Number(e.headers.get("x-stk-time-ms")) - Date.now(); q.recorded_ms = body.recorded_ms = nowMs();
      a = await http("POST", "/v1/count", body);
    }
  } catch (e) {
    if (busy(e.status)) return end(q, got, "away");
    queue.delete(q.seal);
    end(q, got, "not_counted");
    await write({ not_signed: { seal: q.seal, recorded_ms: q.recorded_ms, why: "STK refused it: " + e.status } });
    return;
  }
  await keepGrant(a);
  learnClock(a);
  const r = a.sig ? "counted" : "not_counted";
  await answered(q, a);
  end(q, got, r);
}

async function answered(q, a) {   // STK's answer to a seal: a signed line, or a not_signed line; out of the queue
  const was = queue.delete(q.seal);
  if (a.sig) {
    const line = { row: q.row, nonce: q.nonce, receipt: a.receipt, sig: a.sig };
    if (was) line.from_queue = true;
    await write(line);
    await saveKey(a.receipt.kid);
  } else await write({ not_signed: { seal: q.seal, recorded_ms: q.recorded_ms, why: a.not_signed || "STK did not sign it" } });
}

// No answer in time, or STK not reached: queued, with the grant if one holds, kept before count() resolves.
async function toQueue(q, got) {
  const ended = !inflight.has(q.seal);
  if (ended && got.r !== "away") return got.r;
  if (queue.size >= config.queueMax) {
    if (ended) await write({ not_signed: { seal: q.seal, recorded_ms: q.recorded_ms, why: "the queue is full: not sent" } });
    return "not_counted";                                    // still in flight: its answer, if it comes, is kept
  }
  const g = grantNow();
  const line = g ? { ...q, grant: g.g, grant_sig: g.sig } : { ...q };
  queue.set(q.seal, line);
  await write({ queued: line });
  startSender();
  return "queued";
}

function startSender() {
  if (sending || !queue.size) return;
  sending = true;
  sendQueue().catch(() => {}).finally(() => { sending = false; if (queue.size) setTimeout(startSender, config.queueRetry).unref?.(); });
}

// The queued seals, in the order recorded, as soon as STK answers: each signed one an ordinary line (from_queue: true), its
// receipt with both times; one STK refuses, a not_signed line.
async function sendQueue() {
  while (queue.size) {
    const todo = [...queue].filter(([s]) => !inflight.has(s));
    if (!todo.length) { await new Promise((r) => setTimeout(r, 50)); continue; }   // only seals whose first call has not ended
    const [seal, x] = todo[0];
    const body = { unit: x.unit, seal, recorded_ms: x.recorded_ms };
    if (x.grant) { body.grant = x.grant; body.grant_sig = x.grant_sig; }
    let a;
    try { a = await http("POST", "/v1/count", body); }
    catch (e) {
      if (busy(e.status)) return;                            // not reached: tried again in queueRetry ms
      queue.delete(seal);
      await write({ not_signed: { seal, recorded_ms: x.recorded_ms, why: "STK refused it: " + e.status } });
      continue;
    }
    await keepGrant(a);
    await answered(x, a);
  }
}

// Waits until the queue is empty or ms pass: true when empty. Call it before a process ends.
export async function flush(ms = 30000) {
  await readSaved();
  const end_ = Date.now() + ms;
  while (Date.now() < end_) {
    if (!queue.size) return true;
    if (!sending) startSender();
    await new Promise((r) => setTimeout(r, 50));
  }
  return !queue.size;
}

async function saveKey(kid) {   // the receipt's public key, once a day: the lines can be checked with nothing of STK running
  const d = today();
  if (kids.day !== d) {
    kids.day = d; kids.set = new Set();
    if (!config.onRow) {
      try { for (const t of (await readFile(join(config.rowsDir, d + ".jsonl"), "utf8")).split("\n")) if (t.includes('"key"')) { try { kids.set.add(JSON.parse(t).key.kid); } catch {} } } catch {}
    }
  }
  if (kids.set.has(kid)) return;
  kids.set.add(kid);
  try { const r = await http("GET", "/v1/rules?keys=1&kid=" + encodeURIComponent(kid), undefined, false); if (r.keys.length) await write({ key: r.keys[0] }); }
  catch { kids.set.delete(kid); }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const u = (process.argv[2] || "").trim().toLowerCase();
  if (!UNIT.test(u)) { console.error("node stk.mjs <unit>   (prints the row and the seal count() would send; sends nothing, bills nothing)"); process.exit(1); }
  const t = rowText({ unit: u });
  console.log("row:", t);
  console.log("seal:", sealOf(randomBytes(32), t), "(sends nothing)");
}
