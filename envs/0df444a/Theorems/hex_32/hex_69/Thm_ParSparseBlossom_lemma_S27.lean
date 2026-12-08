-- Prove2me | Theorems.hex_32.hex_69.Thm_ParSparseBlossom_lemma_S27
-- name    : ParSparseBlossom.lemma_S27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:39.481646+00:00
-- url     : https://prove2.me/theorems/32690072-c06c-5d2e-926d-628e6e50c037
-- title:
--   Lemma S27 — an inherited matching configuration is touched by at most one of two same-level processing clusters
-- statement:
--   Under the hypotheses of Lemma S26, consider the hierarchical execution of the hierarchy $H$ on $D$, and let $P\ne Q$ be level-$k$ processing clusters. If the configurations inherited after levels $1,\dots,k-1$ exist, then every inherited matching configuration is touched by at most one of the runs of $P$ and $Q$ before they stop.
--
--   Differences from the source:
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - reading: touched: "an event in its sparse-blossom execution modifies the intermediate state associated with any active detector belonging to that configuration" → at some integer time, a top-level node of the run containing a detector of the configuration is not one of the configuration's own top-level nodes; reason: the intermediate state of a detector is its top-level node and status
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S27, p. 32

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S27 (arXiv:2609.12262v1, p. 32), unique touching of inherited matching configurations:
under the conditions of Lemma S26, let `P ≠ Q` be level-`k` processing clusters of the hierarchy.
In the hierarchical execution, any matching configuration inherited at level `k` is touched by at
most one of the runs of `P` and `Q` before they stop. -/
theorem lemma_S27 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (D : Set V) (hD : D ∩ W.bd = ∅) (dV bV : ℕ → ℝ)
    (hsc : ScaleSeq dV bV) (H : ℕ → Set (Set V)) (hH : W.IsHierarchy D dV bV H)
    (hcond : CondS26 dV bV) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ)
    (k : ℕ) (I : Set (SBState V)) (hI : W.hierInherited ρ D H (k - 1) = some I)
    (P Q : Set V) (hP : P ∈ H k) (hQ : Q ∈ H k) (hPQ : P ≠ Q) :
    ∀ σ ∈ I, ¬ (W.Touched ρ (WGraph.clusterInit D I P) σ ∧
      W.Touched ρ (WGraph.clusterInit D I Q) σ) := by sorry

end ParSparseBlossom
