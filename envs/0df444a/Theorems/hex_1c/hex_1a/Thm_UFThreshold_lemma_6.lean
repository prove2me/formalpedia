-- Prove2me | Theorems.hex_1c.hex_1a.Thm_UFThreshold_lemma_6
-- name    : UFThreshold.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:48.911674+00:00
-- url     : https://prove2.me/theorems/1c1a9c17-31ba-5b01-85a6-673d66542c28
-- title:
--   Lemma 6 — doubly exponential bound on $\mathbb P[e\in\mathsf N_k]$ (corrected: condition (6) for all $k\ge0$)
-- statement:
--   Let $G=(V,E)$ be a graph and let $N$ be a random set of edges such that $\mathbb P[N\supseteq S]\le\tilde p^{|S|}$ for every finite set $S$ of edges, for some rate $\tilde p\ge0$. Suppose there are constants $\Lambda,\Delta>0$ with the locality condition
--
--   $$
--   |B_e(r)|\le\Lambda r^\Delta\qquad\text{for all } e\in E,\ r\in\mathbb Z_{>0}, \tag{5}
--   $$
--
--   that $(d_k)$, $(b_k)$ are increasing, and that
--
--   $$
--   b_k\ge d_k>0,\qquad d_{k+1}\ge 4d_k+3b_k \tag{6}
--   $$
--
--   hold for all $k\ge0$. Then for every edge $e$ and every $k\ge0$,
--
--   $$
--   \mathbb P[e\in\mathsf N_k]\le\tilde p^{\,2^k}\prod_{j=0}^{k-1}\Big[\Lambda\Big(b_{k-j-1}+\frac{d_{k-j-1}}2\Big)^{\Delta}\Big]^{2^j}, \tag{8}
--   $$
--
--   i.e. $p_k:=\sup_{e\in E}\mathbb P[e\in\mathsf N_k]$ is bounded by the right-hand side (7).
--
--   This is the high-probability clustering bound of the paper: below a threshold, the probability that an edge survives to level $k$ decays doubly exponentially in $k$.
--
--   Differences from the source:
--   - correction: (6) holds for all k ≥ 1 → (6) holds for all k ≥ 0 (b_k ≥ d_k > 0 and 4 d_k + 3 b_k ≤ d_{k+1}); reason: with k ≥ 1 the lemma is false: on a path graph (Λ = 3, Δ = 1) take d_0 = 1, b_0 = 100, d_1 = 2, b_1 = 101, d_2 = 311, ... (increasing, (6) for k ≥ 1) and N = {e, e'} with dist(e, e') = 50 with probability p̃², else ∅; then e ∈ N_2 with probability p̃², while (8) gives about 2.8·10^7 p̃^4 (DISPROOF.md §2). Lemma S8, from which the lemma 'directly follows', assumes its condition for all k ≥ 0. Excluded: sequences violating (6) at k = 0 only
--   - reading: 'we choose increasing sequences of parameters {d_k}, {b_k}' (Methods, p. 6) → hypothesis ScaleSeq d b (monotone, b_k ≥ d_k > 0); reason: standing assumption of the Methods paragraph introducing level-k clusters and of Definition S5 (S30)
--   - encoding: p_k := max_{e∈E} P[e ∈ N_k] ≤ RHS → the bound for every edge e; reason: equivalent to the bound on the supremum
--   - encoding: N randomly specified subset; any subset S of edges → a random set N : Ω → Set E on a probability space, P[N ⊇ S] ≤ p̃^{|S|} for finite S, probabilities as outer measures; reason: the cylinder events of finite sets determine the model; outer measure equals probability on measurable events
--   - encoding: edge distance in the line graph, min over pairs → line-graph distance in ℕ∞ (+∞ between components); dist(C,C') > B as 'every pair farther than B' (+∞ for an empty set); reason: Lean convention; same values whenever the paper's distances are defined
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Lemma 6, p. 6

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

open MeasureTheory

namespace UFThreshold

/-- Lemma 6 (arXiv:2602.20238v2, p. 6), with the scale condition (6),
`b_k ≥ d_k > 0`, `d_{k+1} ≥ 4 d_k + 3 b_k`, required for all `k ≥ 0` (printed: `k ≥ 1`, which is
false at `k = 0`) and the increasing sequences of the Methods (Definition S5 (S30)): if the
random faulty-edge set `N`
satisfies `P[N ⊇ S] ≤ p̃^{|S|}` and the graph satisfies the locality condition (5), then for every
edge `e` and level `k`,
`P[e ∈ N_k] ≤ p̃^{2^k} ∏_{j<k} [Λ (b_{k-j-1} + d_{k-j-1}/2)^Δ]^{2^j}` (7)-(8). -/
theorem lemma_6 {V : Type*} (G : SimpleGraph V) (Λ Δ : ℝ) (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hloc : LocalityBound G Λ Δ) (d b : ℕ → ℝ) (hdb : ScaleSeq d b)
    (hscale : ∀ k, 4 * d k + 3 * b k ≤ d (k + 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → Set G.edgeSet) (p : ℝ) (hp : 0 ≤ p) (hN : HasEdgeRate G μ N p)
    (k : ℕ) (e : G.edgeSet) :
    μ {ω | e ∈ unclustered G d b (N ω) k} ≤
      ENNReal.ofReal (p ^ (2 ^ k) * clusterProduct Λ Δ d b k) := by sorry

end UFThreshold
