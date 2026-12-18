-- Prove2me | Theorems.hex_41.hex_1a.Thm_WaterFillingMinimax_theorem_1
-- name    : WaterFillingMinimax.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:33.614313+00:00
-- url     : https://prove2.me/theorems/411a02a9-1782-5651-9ee2-561e275a51b9
-- title:
--   Theorem 1 — water-filling is majorization minimal: some nested $E'$ has $\mathrm{WF}(E)\preceq\mathbb E[\mathcal A(E')]$ and $\mathrm{OPT}(E')\preceq\mathrm{OPT}(E)$
-- statement:
--   Fix $n,m\in\mathbb N$ and $q>0$. Let $\mathcal A$ be a (possibly randomized) allocation policy and $E\in\mathcal E_{n,m,q}$ a request sequence. Then there is a nested sequence $E'\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ with
--   $$\mathrm{WF}(E)\preceq\mathbb E[\mathcal A(E')]\quad\text{and}\quad\mathrm{OPT}(E')\preceq\mathrm{OPT}(E).$$
--   The expectation is over the randomness of $\mathcal A$. $E'$ has the same $n$, $m$ and $q$ and may depend on $\mathcal A$.
--
--   Differences from the source:
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Theorem 1, p. 9

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Theorem 1** (water-filling is Majorization Minimal; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Theorem 1, p. 9).
Fix `n, m ∈ ℕ` and `q > 0`. Given any (possibly randomized) allocation policy `A` and any request
sequence `E ∈ E_{n,m,q}`, there is a nested sequence `E' ∈ E^nest_{n,m,q}` for which
`WF(E) ⪯ E[A(E')]` and `OPT(E) ⪰ OPT(E')`. The expectation is over the randomness of `A`.

Formalization Note: a randomized policy is a probability space `(Ω, μ)` with a deterministic
non-anticipating policy `A ω` for every `ω` and `ω ↦ A_ω(E)` measurable (`IsRandPolicy`);
`expLoad μ A E'` is `E[A(E')]`. `E'` has the same `n`, `m` and `q` and may depend on `A`.
`OPT(E) ⪰ OPT(E')` is `Majorized (OPT E') (OPT E)`. For `n = 0` or `m = 0` the class `E_{n,m,q}`
is empty and the statement is vacuous, as in the paper. -/
theorem theorem_1 {n m : ℕ} {q : ℝ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
    (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    ∃ E' ∈ nestClass n m q, Majorized (WF E) (expLoad μ A E') ∧ Majorized (OPT E') (OPT E) := by sorry

end WaterFillingMinimax
