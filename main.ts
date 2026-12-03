// Nonogram solver: DP line solving + propagation + probing + budgeted DFS.
// Deterministic: budgets are work counters, never wall-clock or randomness.
const fs = require("fs");
const path = require("path");

const IN = process.env.MAKEFUN_INPUT_DIR || "/input";
const OUT = process.env.MAKEFUN_OUTPUT_DIR || "/output";

// ---- line solver -----------------------------------------------------------
// States: gap b (b blocks done) -> id b (0..B); in-block (b,k) k=1..len_b.
// Transitions precomputed per clue and cached.
const clueCache = new Map();
function clueInfo(blocks) {
  const key = blocks.join(",");
  let info = clueCache.get(key);
  if (info) return info;
  const B = blocks.length;
  const off = new Int32Array(B + 1);
  for (let b = 0; b < B; b++) off[b + 1] = off[b] + blocks[b];
  const NS = B + 1 + off[B];
  const t0 = new Int16Array(NS).fill(-1);
  const t1 = new Int16Array(NS).fill(-1);
  for (let b = 0; b <= B; b++) {
    t0[b] = b;
    if (b < B) t1[b] = B + 1 + off[b];
  }
  for (let b = 0; b < B; b++) {
    for (let k = 1; k <= blocks[b]; k++) {
      const s = B + 1 + off[b] + k - 1;
      if (k < blocks[b]) t1[s] = s + 1;
      if (k === blocks[b]) t0[s] = b + 1;
    }
  }
  const accept = new Uint8Array(NS);
  accept[B] = 1;
  if (B > 0) accept[B + 1 + off[B - 1] + blocks[B - 1] - 1] = 1;
  info = { NS, t0, t1, accept };
  clueCache.set(key, info);
  return info;
}

// Scratch buffers (max line 256, max states 512)
const MAXN = 256, MAXS = 512;
const Fbuf = new Uint8Array((MAXN + 1) * MAXS);
const Bbuf = new Uint8Array((MAXN + 1) * MAXS);
const lineOut = new Int8Array(MAXN);

// Solve one line. cells: Int8Array (values -1/0/1) length>=n. Writes forced
// values into lineOut[0..n). Returns false on contradiction.
function solveLine(cells, blocks, n, ctx) {
  const { NS, t0, t1, accept } = clueInfo(blocks);
  ctx.work += n * NS;
  const span = (n + 1) * NS;
  Fbuf.fill(0, 0, span);
  Bbuf.fill(0, 0, span);
  Fbuf[0] = 1;
  for (let i = 0; i < n; i++) {
    const known = cells[i];
    const fi = i * NS, fn = fi + NS;
    for (let s = 0; s < NS; s++) {
      if (!Fbuf[fi + s]) continue;
      if (known !== 0) { const t = t1[s]; if (t >= 0) Fbuf[fn + t] = 1; }
      if (known !== 1) { const t = t0[s]; if (t >= 0) Fbuf[fn + t] = 1; }
    }
  }
  const bn0 = n * NS;
  for (let s = 0; s < NS; s++) if (accept[s]) Bbuf[bn0 + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const known = cells[i];
    const bi = i * NS, bn = bi + NS;
    for (let s = 0; s < NS; s++) {
      if (known !== 0) { const t = t1[s]; if (t >= 0 && Bbuf[bn + t]) { Bbuf[bi + s] = 1; continue; } }
      if (known !== 1) { const t = t0[s]; if (t >= 0 && Bbuf[bn + t]) Bbuf[bi + s] = 1; }
    }
  }
  for (let i = 0; i < n; i++) {
    const known = cells[i];
    if (known !== -1) { lineOut[i] = known; continue; }
    let canFill = false, canEmpty = false;
    const fi = i * NS, bn = fi + NS;
    for (let s = 0; s < NS; s++) {
      if (!Fbuf[fi + s]) continue;
      if (!canFill) { const t = t1[s]; if (t >= 0 && Bbuf[bn + t]) canFill = true; }
      if (!canEmpty) { const t = t0[s]; if (t >= 0 && Bbuf[bn + t]) canEmpty = true; }
      if (canFill && canEmpty) break;
    }
    if (!canFill && !canEmpty) return false;
    lineOut[i] = canFill === canEmpty ? -1 : (canFill ? 1 : 0);
  }
  return true;
}

// Counting DP: fill probability per cell (capped counts). Returns Float64Array
// probs (length n) or null on contradiction. Used only for branch choice.
const CbufF = new Float64Array((MAXN + 1) * MAXS);
const CbufB = new Float64Array((MAXN + 1) * MAXS);
const CAP = 1e12;
function lineProbs(cells, blocks, n, ctx) {
  const { NS, t0, t1, accept } = clueInfo(blocks);
  ctx.work += n * NS;
  const span = (n + 1) * NS;
  CbufF.fill(0, 0, span);
  CbufB.fill(0, 0, span);
  CbufF[0] = 1;
  for (let i = 0; i < n; i++) {
    const known = cells[i];
    const fi = i * NS, fn = fi + NS;
    for (let s = 0; s < NS; s++) {
      const v = CbufF[fi + s];
      if (!v) continue;
      if (known !== 0) { const t = t1[s]; if (t >= 0) CbufF[fn + t] = Math.min(CAP, CbufF[fn + t] + v); }
      if (known !== 1) { const t = t0[s]; if (t >= 0) CbufF[fn + t] = Math.min(CAP, CbufF[fn + t] + v); }
    }
  }
  const bn0 = n * NS;
  for (let s = 0; s < NS; s++) if (accept[s]) CbufB[bn0 + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const known = cells[i];
    const bi = i * NS, bn = bi + NS;
    for (let s = 0; s < NS; s++) {
      let v = 0;
      if (known !== 0) { const t = t1[s]; if (t >= 0) v += CbufB[bn + t]; }
      if (known !== 1) { const t = t0[s]; if (t >= 0) v += CbufB[bn + t]; }
      CbufB[bi + s] = Math.min(CAP, v);
    }
  }
  const total = CbufB[0];
  if (!total) return null;
  const probs = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const known = cells[i];
    if (known !== -1) { probs[i] = known; continue; }
    let fill = 0;
    const fi = i * NS, bn = fi + NS;
    for (let s = 0; s < NS; s++) {
      const v = CbufF[fi + s];
      if (!v) continue;
      const t = t1[s];
      if (t >= 0) fill += v * CbufB[bn + t];
    }
    probs[i] = Math.min(1, fill / total);
  }
  return probs;
}

// ---- puzzle solver ---------------------------------------------------------
function solvePuzzle(W, H, rowClues, colClues, budget) {
  const N = W * H;
  const ctx = { work: 0, budget };
  const lineCells = new Int8Array(Math.max(W, H));
  let best = new Int8Array(N).fill(-1);
  let bestKnown = -1;
  let nodes = 0;

  function noteBest(g) {
    let c = 0;
    for (let i = 0; i < N; i++) if (g[i] !== -1) c++;
    if (c > bestKnown) { bestKnown = c; best = Int8Array.from(g); }
  }

  function propagate(grid, queue) {
    const inQ = new Uint8Array(H + W);
    const q = [];
    for (const l of queue) if (!inQ[l]) { inQ[l] = 1; q.push(l); }
    let head = 0;
    while (head < q.length) {
      const l = q[head++];
      inQ[l] = 0;
      if (ctx.work > ctx.budget) return true;
      const isRow = l < H;
      const idx = isRow ? l : l - H;
      const n = isRow ? W : H;
      const blocks = isRow ? rowClues[idx] : colClues[idx];
      let unknowns = 0;
      for (let i = 0; i < n; i++) { lineCells[i] = isRow ? grid[idx * W + i] : grid[i * W + idx]; if (lineCells[i] === -1) unknowns++; }
      if (unknowns === 0) {
        // fast verify: runs must match clue
        let bi = 0, run = 0, ok = true;
        for (let i = 0; i <= n; i++) {
          const v = i < n ? lineCells[i] : 0;
          if (v === 1) run++;
          else if (run) { if (bi >= blocks.length || blocks[bi] !== run) { ok = false; break; } bi++; run = 0; }
        }
        if (!ok || bi !== blocks.length) return false;
        continue;
      }
      if (!solveLine(lineCells, blocks, n, ctx)) return false;
      for (let i = 0; i < n; i++) {
        if (lineOut[i] === -1) continue;
        const p = isRow ? idx * W + i : i * W + idx;
        if (grid[p] === -1) {
          grid[p] = lineOut[i];
          const perp = isRow ? H + i : i;
          if (!inQ[perp]) { inQ[perp] = 1; q.push(perp); }
        } else if (grid[p] !== lineOut[i]) return false;
      }
    }
    return true;
  }

  function allLines() {
    const a = [];
    for (let i = 0; i < H + W; i++) a.push(i);
    return a;
  }

  function isComplete(g) {
    for (let i = 0; i < N; i++) if (g[i] === -1) return false;
    return true;
  }

  function probe(grid, maxProbes, maxSum) {
    let probes = 0;
    let progress = true;
    while (progress && probes < maxProbes && ctx.work <= ctx.budget) {
      progress = false;
      const rowU = new Int32Array(H), colU = new Int32Array(W);
      for (let r = 0; r < H; r++) for (let c = 0; c < W; c++)
        if (grid[r * W + c] === -1) { rowU[r]++; colU[c]++; }
      const cand = [];
      for (let r = 0; r < H; r++) for (let c = 0; c < W; c++)
        if (grid[r * W + c] === -1 && rowU[r] + colU[c] <= maxSum) cand.push([rowU[r] + colU[c], r * W + c]);
      cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      for (const [, p] of cand) {
        if (probes >= maxProbes || ctx.work > ctx.budget) break;
        if (grid[p] !== -1) continue;
        const r = (p / W) | 0, c = p % W;
        probes++;
        const g1 = Int8Array.from(grid); g1[p] = 1;
        if (!propagate(g1, [r, H + c])) {
          grid[p] = 0;
          if (!propagate(grid, [r, H + c])) return false;
          progress = true;
          continue;
        }
        const g0 = Int8Array.from(grid); g0[p] = 0;
        if (!propagate(g0, [r, H + c])) {
          grid[p] = 1;
          if (!propagate(grid, [r, H + c])) return false;
          progress = true;
          continue;
        }
        let applied = false;
        for (let i = 0; i < N; i++) {
          if (grid[i] === -1 && g1[i] !== -1 && g1[i] === g0[i]) {
            grid[i] = g1[i]; applied = true;
          }
        }
        if (applied) {
          if (!propagate(grid, allLines())) return false;
          progress = true;
        }
      }
    }
    return true;
  }

  // Enumerate placements of a line (up to limit), values ordered by probs.
  function enumPlacements(cells, blocks, n, probs, limit) {
    const { NS, t0, t1, accept } = clueInfo(blocks);
    ctx.work += n * NS;
    const span = (n + 1) * NS;
    Bbuf.fill(0, 0, span);
    const bn0 = n * NS;
    for (let s = 0; s < NS; s++) if (accept[s]) Bbuf[bn0 + s] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const known = cells[i];
      const bi = i * NS, bn = bi + NS;
      for (let s = 0; s < NS; s++) {
        if (known !== 0) { const t = t1[s]; if (t >= 0 && Bbuf[bn + t]) { Bbuf[bi + s] = 1; continue; } }
        if (known !== 1) { const t = t0[s]; if (t >= 0 && Bbuf[bn + t]) Bbuf[bi + s] = 1; }
      }
    }
    const out = [];
    const cur = new Int8Array(n);
    (function rec(i, s) {
      if (out.length >= limit) return;
      if (i === n) { if (accept[s]) out.push(Int8Array.from(cur)); return; }
      const known = cells[i];
      const order = known !== -1 ? [known] : (probs && probs[i] >= 0.5 ? [1, 0] : [0, 1]);
      for (const v of order) {
        const t = v === 1 ? t1[s] : t0[s];
        if (t < 0 || !Bbuf[(i + 1) * NS + t]) continue;
        cur[i] = v;
        rec(i + 1, t);
        if (out.length >= limit) return;
      }
    })(0, 0);
    return out;
  }

  // Branch choice: line with fewest unknowns. If it has few placements,
  // branch multi-way on placements; else branch on its most certain cell.
  function pickBranch(grid) {
    const rowU = new Int32Array(H), colU = new Int32Array(W);
    for (let r = 0; r < H; r++) for (let c = 0; c < W; c++)
      if (grid[r * W + c] === -1) { rowU[r]++; colU[c]++; }
    let bestLine = -1, bestU = Infinity;
    for (let r = 0; r < H; r++) if (rowU[r] > 0 && rowU[r] < bestU) { bestU = rowU[r]; bestLine = r; }
    for (let c = 0; c < W; c++) if (colU[c] > 0 && colU[c] < bestU) { bestU = colU[c]; bestLine = H + c; }
    if (bestLine < 0) return null;
    const isRow = bestLine < H;
    const idx = isRow ? bestLine : bestLine - H;
    const n = isRow ? W : H;
    for (let i = 0; i < n; i++) lineCells[i] = isRow ? grid[idx * W + i] : grid[i * W + idx];
    const probs = lineProbs(lineCells, isRow ? rowClues[idx] : colClues[idx], n, ctx);
    const count = probs ? CbufB[0] : Infinity;
    if (probs && count <= 24) {
      let enumProbs = probs;
      if (hint) {
        enumProbs = new Float64Array(n);
        for (let i = 0; i < n; i++) enumProbs[i] = hint[isRow ? idx * W + i : i * W + idx] ? 0.9 : 0.1;
      }
      const placements = enumPlacements(lineCells, isRow ? rowClues[idx] : colClues[idx], n, enumProbs, 25);
      if (placements.length > 0 && placements.length <= 24) {
        const cells = [];
        for (let i = 0; i < n; i++) cells.push(isRow ? idx * W + i : i * W + idx);
        return { line: bestLine, cells, placements };
      }
    }
    let certP = -1, certScore = -1, certProb = 0.5;
    for (let i = 0; i < n; i++) {
      if (lineCells[i] !== -1) continue;
      const pr = probs ? probs[i] : 0.5;
      const score = Math.abs(pr - 0.5);
      if (score > certScore) {
        certScore = score;
        certP = isRow ? idx * W + i : i * W + idx;
        certProb = pr;
      }
    }
    if (certP < 0) return null;
    return { p: certP, prob: certProb };
  }

  let solution = null;
  let hint = null;
  function dfs(grid, depth, seed) {
    if (solution || ctx.work > ctx.budget) return;
    nodes++;
    if (!propagate(grid, seed)) return;
    noteBest(grid);
    if (isComplete(grid)) { solution = Int8Array.from(grid); return; }
    if (depth === 0) {
      if (!probe(grid, 400, 16)) return;
      noteBest(grid);
      if (isComplete(grid)) { solution = Int8Array.from(grid); return; }
      if (ctx.work > ctx.budget) return;
    } else if (depth <= 2) {
      if (!probe(grid, 30, 12)) return;
      noteBest(grid);
      if (isComplete(grid)) { solution = Int8Array.from(grid); return; }
      if (ctx.work > ctx.budget) return;
    }
    const br = pickBranch(grid);
    if (!br) { solution = Int8Array.from(grid); return; }
    if (br.placements) {
      const seedLines = [br.line];
      for (let i = 0; i < br.cells.length; i++) {
        const p = br.cells[i];
        seedLines.push(br.line < H ? H + (p % W) : (p / W) | 0);
      }
      for (const pl of br.placements) {
        const g = Int8Array.from(grid);
        for (let i = 0; i < br.cells.length; i++) g[br.cells[i]] = pl[i];
        dfs(g, depth + 1, seedLines);
        if (solution || ctx.work > ctx.budget) return;
      }
      return;
    }
    if (br.p < 0) { solution = Int8Array.from(grid); return; }
    const order = hint ? [hint[br.p], 1 - hint[br.p]] : (br.prob >= 0.5 ? [1, 0] : [0, 1]);
    const r = (br.p / W) | 0, c = br.p % W;
    for (const v of order) {
      const g = Int8Array.from(grid);
      g[br.p] = v;
      dfs(g, depth + 1, [r, H + c]);
      if (solution || ctx.work > ctx.budget) return;
    }
  }

  // ---- local search (block-shift annealing) for loose large puzzles ------
  // Rows always satisfy their clues; moves shift a whole block by one cell
  // (preserving row runs). Cost = sum over columns of min-flips DP distance.
  const costPrev = new Int32Array(MAXS), costCur = new Int32Array(MAXS);
  function lineMinFlips(cells01, blocks, n) {
    const { NS, t0, t1, accept } = clueInfo(blocks);
    const INF = 1e9;
    costPrev.fill(INF, 0, NS);
    costPrev[0] = 0;
    for (let i = 0; i < n; i++) {
      costCur.fill(INF, 0, NS);
      const cell = cells01[i];
      for (let s = 0; s < NS; s++) {
        const v = costPrev[s];
        if (v >= INF) continue;
        const a = t1[s]; if (a >= 0) costCur[a] = Math.min(costCur[a], v + (cell === 1 ? 0 : 1));
        const b = t0[s]; if (b >= 0) costCur[b] = Math.min(costCur[b], v + (cell === 0 ? 0 : 1));
      }
      costPrev.set(costCur.subarray(0, NS));
    }
    let best = INF;
    for (let s = 0; s < NS; s++) if (accept[s]) best = Math.min(best, costPrev[s]);
    return best;
  }
  const colCells = new Int8Array(MAXN);
  function colCostOf(g, c) {
    for (let r = 0; r < H; r++) colCells[r] = g[r * W + c];
    ctx.work += H * 40;
    return lineMinFlips(colCells, colClues[c], H);
  }

  // Closest valid string to cells01 under clue (min flips), via DP backtrace.
  const argCost = new Int32Array((MAXN + 1) * MAXS);
  function lineArgmin(cells01, blocks, n) {
    const { NS, t0, t1, accept } = clueInfo(blocks);
    ctx.work += n * NS;
    const INF = 1e9;
    const span = (n + 1) * NS;
    argCost.fill(INF, 0, span);
    argCost[0] = 0;
    for (let i = 0; i < n; i++) {
      const cell = cells01[i];
      const ci = i * NS, cn = ci + NS;
      for (let s = 0; s < NS; s++) {
        const v = argCost[ci + s];
        if (v >= INF) continue;
        const a = t1[s]; if (a >= 0) argCost[cn + a] = Math.min(argCost[cn + a], v + (cell === 1 ? 0 : 1));
        const b = t0[s]; if (b >= 0) argCost[cn + b] = Math.min(argCost[cn + b], v + (cell === 0 ? 0 : 1));
      }
    }
    let s = -1, best = INF;
    const bn = n * NS;
    for (let t = 0; t < NS; t++) if (accept[t] && argCost[bn + t] < best) { best = argCost[bn + t]; s = t; }
    const out = new Int8Array(n);
    for (let i = n - 1; i >= 0; i--) {
      const cell = cells01[i];
      const ci = i * NS;
      let found = false;
      for (let p = 0; p < NS && !found; p++) {
        const v = argCost[ci + p];
        if (v >= INF) continue;
        if (t1[p] === s && v + (cell === 1 ? 0 : 1) === argCost[ci + NS + s]) { out[i] = 1; s = p; found = true; }
        else if (t0[p] === s && v + (cell === 0 ? 0 : 1) === argCost[ci + NS + s]) { out[i] = 0; s = p; found = true; }
      }
    }
    return out;
  }

  // Sample a row placement consistent with known cells, weighted by DP
  // counts and per-cell fill weights wts[i] in (0,1).
  function samplePlacement(cells, blocks, n, rng, wts) {
    const { NS, t0, t1, accept } = clueInfo(blocks);
    ctx.work += n * NS;
    const span = (n + 1) * NS;
    CbufB.fill(0, 0, span);
    const bn0 = n * NS;
    for (let s = 0; s < NS; s++) if (accept[s]) CbufB[bn0 + s] = 1;
    for (let i = n - 1; i >= 0; i--) {
      const known = cells[i];
      const bi = i * NS, bn = bi + NS;
      const w1 = wts ? wts[i] : 0.5, w0 = 1 - w1;
      for (let s = 0; s < NS; s++) {
        let v = 0;
        if (known !== 0) { const t = t1[s]; if (t >= 0) v += CbufB[bn + t] * w1; }
        if (known !== 1) { const t = t0[s]; if (t >= 0) v += CbufB[bn + t] * w0; }
        CbufB[bi + s] = Math.min(CAP, v);
      }
    }
    if (!CbufB[0]) return null;
    const out = new Int8Array(n);
    let s = 0;
    for (let i = 0; i < n; i++) {
      const known = cells[i];
      const bn = (i + 1) * NS;
      const pw1 = wts ? wts[i] : 0.5, pw0 = 1 - pw1;
      let w1 = 0, w0 = 0;
      if (known !== 0) { const t = t1[s]; if (t >= 0) w1 = CbufB[bn + t] * pw1; }
      if (known !== 1) { const t = t0[s]; if (t >= 0) w0 = CbufB[bn + t] * pw0; }
      const pick1 = w0 === 0 || (w1 > 0 && rng() * (w1 + w0) < w1);
      out[i] = pick1 ? 1 : 0;
      s = pick1 ? t1[s] : t0[s];
    }
    return out;
  }

  function localSearch(sound) {
    // mulberry32, seeded from puzzle shape only (deterministic)
    let seed = (W * 1000003 + H * 9176 + 12345) >>> 0;
    for (const cl of rowClues) for (const b of cl) seed = (seed * 31 + b) >>> 0;
    for (const cl of colClues) for (const b of cl) seed = (seed * 31 + b) >>> 0;
    let st = seed >>> 0;
    function rng() {
      st = (st + 0x6D2B79F5) >>> 0;
      let t = st;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    }
    const g = new Int8Array(N);
    const colCosts = new Int32Array(W);
    let total = 0;
    // column fill-probabilities from sound grid, for weighted init
    const colProb = new Float64Array(N).fill(0.5);
    for (let c = 0; c < W; c++) {
      for (let r = 0; r < H; r++) lineCells[r] = sound[r * W + c];
      const pr = lineProbs(lineCells, colClues[c], H, ctx);
      if (pr) for (let r = 0; r < H; r++) colProb[r * W + c] = Math.min(0.97, Math.max(0.03, pr[r]));
    }
    const wts = new Float64Array(MAXN);
    function initGrid() {
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) { lineCells[c] = sound[r * W + c]; wts[c] = colProb[r * W + c]; }
        const pl = samplePlacement(lineCells, rowClues[r], W, rng, wts);
        if (!pl) return false;
        for (let c = 0; c < W; c++) g[r * W + c] = pl[c];
      }
      total = 0;
      for (let c = 0; c < W; c++) { colCosts[c] = colCostOf(g, c); total += colCosts[c]; }
      return true;
    }
    if (!initGrid()) return null;
    let bestG = Int8Array.from(g), bestCost = total;
    let sinceImprove = 0;
    const ITER_WORK = 9000; // approx work units per iteration (2 column DPs)
    let iter = 0;
    const iterBudget = Math.max(0, Math.floor((ctx.budget - ctx.work) / ITER_WORK));
    const desired = new Int8Array(N);
    while (total > 0 && iter < iterBudget && ctx.work < ctx.budget) {
      iter++;
      ctx.work += ITER_WORK;
      sinceImprove++;
      if (iter % 40 === 0) {
        // LNS: desired = closest valid columns; resample a few rows toward it
        for (let c = 0; c < W; c++) {
          for (let r = 0; r < H; r++) colCells[r] = g[r * W + c];
          const am = lineArgmin(colCells, colClues[c], H);
          for (let r = 0; r < H; r++) desired[r * W + c] = am[r];
        }
        const savedRows = [];
        const rowsPicked = [];
        const k = 6;
        for (let j = 0; j < k; j++) {
          const r = (rng() * H) | 0;
          rowsPicked.push(r);
          savedRows.push(g.slice(r * W, r * W + W));
          for (let c = 0; c < W; c++) {
            lineCells[c] = sound[r * W + c];
            wts[c] = desired[r * W + c] === 1 ? 0.88 : 0.12;
          }
          const pl = samplePlacement(lineCells, rowClues[r], W, rng, wts);
          if (pl) for (let c = 0; c < W; c++) g[r * W + c] = pl[c];
        }
        let newTotal = 0;
        const newCosts = new Int32Array(W);
        for (let c = 0; c < W; c++) { newCosts[c] = colCostOf(g, c); newTotal += newCosts[c]; }
        const Tl = 0.9 * Math.pow(0.03 / 0.9, iter / Math.max(1, iterBudget)) + 0.03;
        if (newTotal <= total || rng() < Math.exp(-(newTotal - total) / (Tl * 8))) {
          colCosts.set(newCosts);
          total = newTotal;
          if (total < bestCost) { bestCost = total; bestG = Int8Array.from(g); sinceImprove = 0; }
        } else {
          for (let j = 0; j < rowsPicked.length; j++) {
            const r = rowsPicked[j];
            g.set(savedRows[j], r * W);
          }
        }
        continue;
      }
      if (sinceImprove > 6000) {
        if (!initGrid()) break;
        sinceImprove = 0;
        if (total < bestCost) { bestCost = total; bestG = Int8Array.from(g); }
        continue;
      }
      const T = 0.9 * Math.pow(0.03 / 0.9, iter / Math.max(1, iterBudget)) + 0.03;
      // targeted move: pick a bad column, then a row, then block near it
      let targetCol = -1;
      if (rng() < 0.75) {
        let bad = 0;
        for (let c = 0; c < W; c++) if (colCosts[c] > 0) bad++;
        if (bad) {
          let k = (rng() * bad) | 0;
          for (let c = 0; c < W; c++) if (colCosts[c] > 0 && k-- === 0) { targetCol = c; break; }
        }
      }
      const r = (rng() * H) | 0;
      // find blocks in row r
      const blocksPos = [];
      let runStart = -1;
      for (let c = 0; c <= W; c++) {
        const v = c < W ? g[r * W + c] : 0;
        if (v === 1 && runStart < 0) runStart = c;
        if (v === 0 && runStart >= 0) { blocksPos.push([runStart, c - 1]); runStart = -1; }
      }
      if (!blocksPos.length) continue;
      let bi = (rng() * blocksPos.length) | 0;
      if (targetCol >= 0) {
        let found = -1, nearest = -1, nd = Infinity;
        for (let i = 0; i < blocksPos.length; i++) {
          const [a, b] = blocksPos[i];
          if (a <= targetCol && targetCol <= b) { found = i; break; }
          const d = targetCol < a ? a - targetCol : targetCol - b;
          if (d < nd) { nd = d; nearest = i; }
        }
        bi = found >= 0 ? found : nearest;
      }
      const [bs, be] = blocksPos[bi];
      const dir = rng() < 0.5 ? -1 : 1;
      // feasibility: gap on the side we move into
      let maxShift = 0;
      if (dir < 0) {
        const limit = bi === 0 ? 0 : blocksPos[bi - 1][1] + 2;
        maxShift = bs - limit;
      } else {
        const limit = bi === blocksPos.length - 1 ? W - 1 : blocksPos[bi + 1][0] - 2;
        maxShift = limit - be;
      }
      if (maxShift <= 0) continue;
      const shift = rng() < 0.08 ? 1 + ((rng() * maxShift) | 0) : 1;
      const ns = bs + dir * shift, ne = be + dir * shift;
      // sound-cell constraint: changed cells are [ns..bs-1] and [be+1..ne] etc.
      let ok = true;
      if (dir < 0) {
        for (let c = ns; c < bs; c++) if (sound[r * W + c] === 0) { ok = false; break; }
        if (ok) for (let c = ne + 1; c <= be; c++) if (sound[r * W + c] === 1) { ok = false; break; }
      } else {
        for (let c = be + 1; c <= ne; c++) if (sound[r * W + c] === 0) { ok = false; break; }
        if (ok) for (let c = bs; c < ns; c++) if (sound[r * W + c] === 1) { ok = false; break; }
      }
      if (!ok) continue;
      // apply
      for (let c = bs; c <= be; c++) g[r * W + c] = 0;
      for (let c = ns; c <= ne; c++) g[r * W + c] = 1;
      const affected = [];
      if (dir < 0) { for (let c = ns; c < bs; c++) affected.push(c); for (let c = ne + 1; c <= be; c++) affected.push(c); }
      else { for (let c = be + 1; c <= ne; c++) affected.push(c); for (let c = bs; c < ns; c++) affected.push(c); }
      let delta = 0;
      const newCosts = [];
      for (const c of affected) { const nc = colCostOf(g, c); newCosts.push(nc); delta += nc - colCosts[c]; }
      if (delta <= 0 || rng() < Math.exp(-delta / T)) {
        for (let i = 0; i < affected.length; i++) colCosts[affected[i]] = newCosts[i];
        total += delta;
        if (total < bestCost) { bestCost = total; bestG = Int8Array.from(g); sinceImprove = 0; }
      } else {
        for (let c = ns; c <= ne; c++) g[r * W + c] = 0;
        for (let c = bs; c <= be; c++) g[r * W + c] = 1;
      }
    }
    return { grid: bestG, cost: bestCost };
  }

  const grid = new Int8Array(N).fill(-1);
  // Phases: DFS 50% -> local search 25% -> DFS with LS hints 25%.
  const fullBudget = ctx.budget;
  ctx.budget = Math.floor(fullBudget * 0.5);
  dfs(grid, 0, allLines());
  if (!solution) {
    const sound = new Int8Array(N).fill(-1);
    if (propagate(sound, allLines())) {
      ctx.budget = Math.floor(fullBudget * 0.75);
      const ls = localSearch(sound);
      if (ls && ls.cost === 0) {
        solution = ls.grid;
      } else if (ls) {
        hint = ls.grid;
        ctx.budget = fullBudget;
        const g2 = Int8Array.from(sound);
        dfs(g2, 1, []);
      }
    }
  }
  return { grid: solution || best, solved: !!solution, work: ctx.work, nodes, bestKnown };
}

// ---- IO --------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split(/\r?\n/);
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const parse = (s) => (s || "0").trim().split(/\s+/).map(Number).filter((x) => x > 0);
  const rowClues = [], colClues = [];
  for (let i = 0; i < H; i++) rowClues.push(parse(lines[1 + i]));
  for (let i = 0; i < W; i++) colClues.push(parse(lines[1 + H + i]));
  return { W, H, rowClues, colClues };
}

function main() {
  let ids = [];
  try { ids = fs.readdirSync(IN).sort(); } catch (e) { return; }
  const puzzles = [];
  let totalArea = 0;
  for (const id of ids) {
    let text;
    try { text = fs.readFileSync(path.join(IN, id, "puzzle.txt"), "utf8"); } catch (e) { continue; }
    const pz = parsePuzzle(text);
    puzzles.push({ id, pz });
    totalArea += pz.W * pz.H;
  }
  const TOTAL_BUDGET = 550000000;
  for (const { id, pz } of puzzles) {
    const share = Math.max(20000000, Math.floor(TOTAL_BUDGET * (pz.W * pz.H) / Math.max(1, totalArea)));
    let result;
    try {
      result = solvePuzzle(pz.W, pz.H, pz.rowClues, pz.colClues, share);
    } catch (e) {
      result = { grid: new Int8Array(pz.W * pz.H).fill(-1), solved: false, work: 0, nodes: 0 };
    }
    const rows = [];
    for (let r = 0; r < pz.H; r++) {
      let s = "";
      for (let c = 0; c < pz.W; c++) s += result.grid[r * pz.W + c] === 1 ? "#" : ".";
      rows.push(s);
    }
    const dir = path.join(OUT, id);
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, "solution.txt"), rows.join("\n") + "\n");
  }
}

main();
