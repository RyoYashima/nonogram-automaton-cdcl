// Nonogram solver: exact line dynamic programming over each clue's automaton gives, in one pass, both exact line
// propagation (a cell value with zero weight is impossible) and belief-propagation messages (each line's cavity
// marginal for every cell, weighted by the crossing lines' messages). A depth-first search fixes the most confident
// cell, propagates, and backtracks on a contradiction. All work is counted, never timed, so runs are deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const EPS = 1e-3;      // messages are kept inside [EPS, 1 - EPS]
const ITERS = 3;       // belief sweeps after each decision
const ROOT_ITERS = 30; // belief sweeps before the first decision
const DAMP = 0.5;      // weight of the old message when updating
const BUDGET = 4e9;    // work units for the whole set
const BTL = 1e9;       // backtracks allowed before a restart (doubles after each restart)
const NOISE = 0.0;     // after a restart, decision ranking noise (deterministic hash)
const CONF_MIN = 0.0;  // below this confidence, run extra belief sweeps before deciding
const EXTRA = 0;       // at most this many extra sweeps per decision
const PMAX = 300;      // probe every unknown cell (both values) once at most this many cells are unknown

let work = 0;
let DEC = 0, BT = 0;

function solvePuzzle(W, H, rows, cols, budget) {
  const N = W * H;
  const val = new Int8Array(N).fill(-1);
  const msg = [new Float64Array(N).fill(0.5), new Float64Array(N).fill(0.5)]; // [from rows, from columns]
  const lines = [];
  for (let r = 0; r < H; r++) lines.push({ cells: Array.from({ length: W }, (_, c) => r * W + c), clue: rows[r], dir: 0 });
  for (let c = 0; c < W; c++) lines.push({ cells: Array.from({ length: H }, (_, r) => r * W + c), clue: cols[c], dir: 1 });
  for (const ln of lines) {
    const sym = [0];
    for (const b of ln.clue) { for (let t = 0; t < b; t++) sym.push(1); sym.push(0); }
    ln.sym = sym;
  }
  const maxL = Math.max(...lines.map((l) => l.sym.length));
  const F = new Float64Array((Math.max(W, H) + 1) * maxL);
  const B = new Float64Array((Math.max(W, H) + 1) * maxL);
  const w1 = new Float64Array(Math.max(W, H));

  // One line: returns -1 on contradiction, else the number of cells it newly fixed (also listed in `fixedList`).
  // Writes this line's messages unless `hard` (pure propagation, used by probing).
  const fixedList = [];
  function line(ln, hard) {
    const { cells, sym, dir } = ln;
    const n = cells.length, L = sym.length;
    const inMsg = msg[1 - dir], outMsg = msg[dir];
    for (let i = 0; i < n; i++) {
      const v = val[cells[i]];
      w1[i] = v >= 0 ? v : hard ? 0.5 : Math.min(1 - EPS, Math.max(EPS, inMsg[cells[i]]));
    }
    let lo = 0, hi = 0;
    const win = (t) => { lo = Math.max(0, t + L - 2 - n); hi = Math.min(L - 1, t); };
    F[0] = 1;
    for (let t = 1; t <= n; t++) {
      win(t - 1);
      const plo = lo, phi = hi;
      win(t);
      work += hi - lo + 1;
      const a = w1[t - 1], b = 1 - a, o = t * L, q = o - L;
      let s = 0;
      for (let p = lo; p <= hi; p++) {
        let x = p > plo ? F[q + p - 1] : 0;
        if (sym[p] === 0 && p <= phi) x += F[q + p];
        x *= sym[p] ? a : b;
        F[o + p] = x;
        s += x;
      }
      if (s === 0) return -1;
      for (let p = lo; p <= hi; p++) F[o + p] /= s;
    }
    win(n);
    for (let p = lo; p <= hi; p++) B[n * L + p] = 1;
    for (let t = n - 1; t >= 0; t--) {
      win(t + 1);
      const nlo = lo, nhi = hi;
      win(t);
      work += hi - lo + 1;
      const a = w1[t], b = 1 - a, u = t * L, d = u + L;
      let s = 0;
      for (let p = lo; p <= hi; p++) {
        let x = sym[p] === 0 && p >= nlo ? B[d + p] * b : 0;
        if (p + 1 <= nhi) x += B[d + p + 1] * (sym[p + 1] ? a : b);
        B[u + p] = x;
        s += x;
      }
      if (s === 0) return -1;
      for (let p = lo; p <= hi; p++) B[u + p] /= s;
    }
    let fixed = 0;
    for (let t = 1; t <= n; t++) {
      const c = cells[t - 1];
      if (val[c] >= 0) continue;
      let s0 = 0, s1 = 0;
      const o2 = t * L;
      win(t);
      for (let p = lo; p <= hi; p++) {
        const x = F[o2 + p] * B[o2 + p];
        if (sym[p]) s1 += x; else s0 += x;
      }
      if (s1 === 0 && s0 === 0) return -1;
      if (s1 === 0) { val[c] = 0; fixed++; fixedList.push(c); continue; }
      if (s0 === 0) { val[c] = 1; fixed++; fixedList.push(c); continue; }
      if (hard) continue;
      const a = w1[t - 1];
      const m1 = s1 / a, m0 = s0 / (1 - a);
      outMsg[c] = DAMP * outMsg[c] + (1 - DAMP) * (m1 / (m1 + m0));
    }
    return fixed;
  }

  // Sweeps every line; returns -1 on contradiction, else how many cells were fixed.
  function sweep() {
    let fixed = 0;
    for (const ln of lines) {
      const r = line(ln);
      if (r < 0) return -1;
      fixed += r;
    }
    return fixed;
  }

  // Propagates to a fixed point with at least `iters` belief sweeps.
  function settle(iters) {
    for (let it = 0; ; it++) {
      const r = sweep();
      if (r < 0) return false;
      if (r === 0 && it + 1 >= iters) return true;
    }
  }

  // Pure propagation from the lines through the given cells, to a fixed point. False on a contradiction.
  const inQ = new Uint8Array(W + H);
  function propQ(cellsChanged) {
    const q = [];
    const add = (c) => {
      const r = (c / W) | 0, k = H + (c % W);
      if (!inQ[r]) { inQ[r] = 1; q.push(r); }
      if (!inQ[k]) { inQ[k] = 1; q.push(k); }
    };
    for (const c of cellsChanged) add(c);
    let ok = true;
    for (let h = 0; h < q.length; h++) {
      const li = q[h];
      inQ[li] = 0;
      if (!ok) continue;
      fixedList.length = 0;
      if (line(lines[li], true) < 0) { ok = false; continue; }
      for (const c of fixedList) add(c);
    }
    return ok;
  }

  // Failed-literal probing with intersection over every unknown cell, repeated until a pass fixes nothing.
  function probeAll() {
    for (;;) {
      let changed = false;
      for (let c = 0; c < N; c++) {
        if (val[c] >= 0) continue;
        const save = val.slice();
        val[c] = 1;
        const ok1 = propQ([c]);
        const s1 = val.slice();
        val.set(save);
        val[c] = 0;
        const ok0 = propQ([c]);
        if (!ok1 && !ok0) return false;
        if (!ok1) { changed = true; continue; }
        if (!ok0) { val.set(s1); changed = true; continue; }
        const both = [];
        for (let k = 0; k < N; k++) {
          if (save[k] < 0 && s1[k] >= 0 && s1[k] === val[k]) both.push(k);
          else val[k] = save[k];
        }
        if (both.length > 0) {
          changed = true;
          if (!propQ(both)) return false;
        }
      }
      if (!changed) return true;
    }
  }
  const unknownCount = () => { let u = 0; for (let k = 0; k < N; k++) if (val[k] < 0) u++; return u; };
  const deep = (o) => (o && unknownCount() <= PMAX ? probeAll() : o);

  const start = work;
  const stack = [];
  let ok = settle(ROOT_ITERS);
  if (!ok) return null;
  const root = val.slice();
  let restarts = 0, bts = 0, limit = BTL, extra = 0;
  for (;;) {
    if (work - start > budget) return null;
    if (ok) {
      let best = -1, bestConf = -1, bestVal = 0;
      for (let c = 0; c < N; c++) {
        if (val[c] >= 0) continue;
        const a = msg[0][c], b = msg[1][c];
        const p = (a * b) / (a * b + (1 - a) * (1 - b));
        let conf = Math.abs(p - 0.5);
        if (restarts > 0) conf += NOISE * ((Math.imul(c + 1, 2654435761) ^ Math.imul(restarts, 40503)) >>> 0) / 4294967296;
        if (conf > bestConf) { bestConf = conf; best = c; bestVal = p > 0.5 ? 1 : 0; }
      }
      if (best < 0) return val;
      if (bestConf < CONF_MIN && extra < EXTRA) {
        extra++;
        ok = settle(1);
        continue;
      }
      extra = 0;
      DEC++;
      stack.push({ saved: val.slice(), cell: best, v: bestVal });
      val[best] = bestVal;
      ok = deep(settle(ITERS));
    } else {
      BT++;
      if (++bts > limit) {
        restarts++;
        bts = 0;
        limit *= 2;
        stack.length = 0;
        val.set(root);
        ok = settle(ITERS);
        continue;
      }
      const top = stack.pop();
      if (top === undefined) return null;
      val.set(top.saved);
      val[top.cell] = 1 - top.v;
      ok = deep(settle(ITERS));
    }
  }
}

function parse(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => (s ?? '0').trim().split(/\s+/).map(Number).filter((x) => x > 0);
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

function runsOf(bits) {
  const out = [];
  let run = 0;
  for (const b of bits) {
    if (b) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function check(P, grid) {
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  for (let r = 0; r < P.H; r++) if (!same(runsOf(grid.slice(r * P.W, (r + 1) * P.W)), P.rows[r])) return false;
  for (let c = 0; c < P.W; c++) {
    const col = [];
    for (let r = 0; r < P.H; r++) col.push(grid[r * P.W + c]);
    if (!same(runsOf(col), P.cols[c])) return false;
  }
  return true;
}

function write(id, P, grid) {
  const rows = [];
  for (let r = 0; r < P.H; r++) {
    let s = '';
    for (let c = 0; c < P.W; c++) s += grid && grid[r * P.W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
}

const jobs = [];
for (const id of readdirSync(IN).sort()) {
  try {
    const P = parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
    write(id, P, null);
    jobs.push({ id, P });
  } catch (e) { /* not an instance */ }
}
jobs.sort((a, b) => a.P.W * a.P.H - b.P.W * b.P.H || (a.id < b.id ? -1 : 1));
for (let k = 0; k < jobs.length; k++) {
  const { id, P } = jobs[k];
  const share = (BUDGET - work) / (jobs.length - k);
  const w0 = work;
  const grid = solvePuzzle(P.W, P.H, P.rows, P.cols, share);
  const good = grid !== null && check(P, grid);
  if (good) write(id, P, grid);
  process.stderr.write(`${id} ${P.W}x${P.H} ${good ? 'solved' : 'UNSOLVED'} work=${((work - w0) / 1e6).toFixed(1)}M dec=${DEC} bt=${BT}\n`);
  DEC = 0; BT = 0;
}
