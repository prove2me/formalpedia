-- Prove2me | Theorems.hex_2c.hex_89.Thm_ParSparseBlossom_lemma_S31
-- name    : ParSparseBlossom.lemma_S31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:27.821488+00:00
-- url     : https://prove2.me/theorems/2c89e765-0fb8-5241-a7c0-8041ced0bae7
-- title:
--   Lemma S31 — hierarchical execution on the associated clusters $P(N_{k,i})$ equals global sparse blossom (corrected: diverging scales)
-- statement:
--   Let $D$ be the detection events of a faulty-edge set $N$ on a finite graph with even positive integer weights, and let $C_{k,i}=P(N_{k,i})$ be the processing clusters associated with the level-$k$ error clusters. Assume (S47), $d^E_k\to\infty$, and the condition (S148) of Lemma S26 for the vertex scales $d^E_k+w_{\max}$, $b^E_k-w_{\max}$ of Lemma S29 (which, with the conversion, is equivalent to Lemma S22's condition (S124)). Then for every tie-breaking rule, the hierarchical execution rule on these processing clusters terminates and produces the same matching result, and hence the same decoding result, as global sparse blossom on $D$ (which also terminates).
--
--   Differences from the source:
--   - correction: error-cluster hierarchy with parameters satisfying the conditions of Lemmas S22 and S26 (no growth condition) → adds d^E_k → ∞; reason: the hierarchy must cover every detection event: for bounded d^E_k two faulty edges farther apart than every d^E_k and closer than b^E_k are never clustered (b^E_k ≥ d^E_k grows while d^E_k stays below their distance), so their detection events are in no processing cluster and are never decoded. Every parameter choice of the paper diverges; excluded cases: bounded d^E_k
--   - reading: "the parameters satisfy the conditions for Lemma S22 and Lemma S26" → (S148) for the vertex scales d^E_k + w_max, b^E_k − w_max; the printed (S124) is dropped as implied; reason: Lemma S29 converts the error clusters to (d^E_k + w_max, b^E_k − w_max)_V-clusters; (S148) for these scales has the same φ_k as (S123) and is the same inequality as (S124); keeping (S124) would add no constraint
--   - reading: "the same matching result, and hence the same decoding result" → both procedures terminate, their final states represent matchings, the matchings coincide, and so do the predicted observable flips for every observable labelling and path selection; reason: the decoding output is a function of the matching result
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
--   - reading: the observed detection events D (SI notation: N ⊆ E denotes the faulty-edge set that induces D, p. 17) → D = W.syndrome N, the non-boundary vertices of odd degree in a faulty-edge set N; reason: standing notation of the Supplementary Information; excluded: detection-event sets induced by no edge set (for those global sparse blossom need not stop)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S31, p. 35

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S31 (arXiv:2609.12262v1, p. 35), correctness of parallel sparse blossom for
faulty-edge-based error clusters (corrected: diverging diameter scales): let `D` be the detection
events of `N` (finite graph, even positive integer weights, any tie-breaking rule), `C_{k,i} =
P(N_{k,i})` the processing clusters associated with the error clusters, and let the parameters
satisfy the conditions of Lemma S26 (S148) for the vertex scales `d^E_k + w_max`, `b^E_k - w_max` of
Lemma S29 (which imply the condition (S124) of Lemma S22), with `d^E_k → ∞`. Then the hierarchical execution
rule on these processing clusters terminates and produces the same matching result, and hence the
same decoding result, as global sparse blossom. -/
theorem lemma_S31 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hS26 : CondS26 (fun k => dE k + W.wmax) (fun k => bE k - W.wmax))
    (hdiv : Tendsto dE atTop atTop) (N : Set W.G.edgeSet) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ) :
    WGraph.SameDecoding (W.ExecFinal ρ (W.syndrome N) (W.errHierarchy dE bE (W.syndrome N) N))
      (W.GlobalFinal ρ (W.syndrome N)) := by sorry

end ParSparseBlossom
