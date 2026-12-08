-- Prove2me | Theorems.hex_31.hex_36.Thm_ParSparseBlossom_lemma_S26
-- name    : ParSparseBlossom.lemma_S26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:17.881889+00:00
-- url     : https://prove2.me/theorems/31360750-fbf9-5abd-84cc-5eca0728d6b3
-- title:
--   Lemma S26 — executing SB clusters stop before merging; $m^V_k\le d^V_k/\varphi_k$
-- statement:
--   Run global sparse blossom on a detection-event set $D$ disjoint from the boundary (finite graph, even positive integer weights, any tie-breaking rule), and let $H$ be a hierarchy of processing clusters whose level-$k$ clusters satisfy the parity condition and the $(d^V_k,b^V_k)_V$-cluster condition in the residual set (scales with (S37)). Let $\varphi_k$ be defined by (S147) and assume $\varphi_k>2d^V_k/b^V_k>0$ for all $k\ge1$. Then (1) any level-$k$ executing SB cluster stops growing before it merges with any distinct level-$k'$ executing SB cluster with $k'\ge k$; (2) $m^V_k\le d^V_k/\varphi_k$.
--
--   Differences from the source:
--   - reading: "level-k processing clusters satisfy the (d^V_k, b^V_k)_V-cluster condition and the parity condition" → H is a hierarchy (IsHierarchy): every level-k cluster C satisfies parity, C ∩ D is a (d^V_k, b^V_k)_V-cluster in the residual set D_k, the clusters partition D; reason: Definition S23: processing clusters are built level by level from the residual sets
--   - reading: executing SB clusters: classes on the set of detectors (Definition S24); the sparse-blossom execution concerned → classes on vertices and mono-edges (as for extended SB clusters) of global sparse blossom on D; a processing cluster contributes its vertices; reason: the proof is "the same as that of Lemma S22"; global sparse blossom is the execution whose stopping the lemma controls
--   - reading: "stops growing before merging with any level-k' extended SB cluster with k' ≥ k" → if a level-k class and a distinct level-k' class (k' ≥ k) are joined at time t + 1, the level-k class is stable (all its SB clusters valid) at time t; reason: formal reading of "stops before merging"
--   - reading: margin: the maximum distance from the boundary of the highest-level cluster inside C̃_t to the boundary of C̃_t (Definitions S21, S25) → m(C̃_t) ≤ m: every vertex and every mono-edge of the class lies within d_V-distance m (to its far end, for a mono-edge) of a vertex of a highest-level cluster contained in the class; reason: pins "boundary" and "distance" in the definition
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
--   - reading: SB clusters (Definition S18): singletons merged on a COLLIDE event between regions of different SB clusters with one region growing; highlighted mono-edges → SB clusters as classes of detectors joined by processed collision events, with the vertices and mono-edges explored by their regions up to time t; reason: pins the merge rule and the explored region in the dynamics model; a collision event always involves a growing (outer) region
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S26, p. 31

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S26 (arXiv:2609.12262v1, pp. 31-32), stopping guarantee on processing clusters: for
global sparse blossom on a detection-event set `D` (finite graph, even positive integer weights,
any tie-breaking rule) and a hierarchy of processing clusters whose level-`k` clusters satisfy the
`(d^V_k, b^V_k)_V`-cluster condition and the parity condition (scales with (S37)), with `φ_k` of
(S147) and `φ_k > 2d^V_k/b^V_k > 0` for all `k` (S148): (1) any level-`k` executing SB cluster stops
growing before merging with any distinct level-`k'` executing SB cluster with `k' ≥ k`;
(2) `m^V_k ≤ d^V_k/φ_k` (S149). -/
theorem lemma_S26 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (D : Set V) (hD : D ∩ W.bd = ∅) (dV bV : ℕ → ℝ)
    (hsc : ScaleSeq dV bV) (H : ℕ → Set (Set V)) (hH : W.IsHierarchy D dV bV H)
    (hcond : CondS26 dV bV) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ) :
    W.StopsBeforeMerge ρ (fresh D) (WGraph.procLevelCl H) ∧
    W.MarginBound ρ (fresh D) (WGraph.procLevelCl H) (fun k => dV k / phiV dV bV k) := by sorry

end ParSparseBlossom
