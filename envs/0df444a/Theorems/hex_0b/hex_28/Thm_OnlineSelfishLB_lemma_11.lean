-- Prove2me | Theorems.hex_0b.hex_28.Thm_OnlineSelfishLB_lemma_11
-- name    : OnlineSelfishLB.lemma_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:49.107621+00:00
-- url     : https://prove2.me/theorems/0b285305-e5c9-5ba1-bfcb-16d3bf0481ea
-- title:
--   Lemma 11: Algorithm 3 is machine-side and job-side monotone
-- statement:
--   For every real $q>1$ and every number $m$ of related machines, Algorithm 3 with independent rounding is machine-side monotone and job-side monotone (Definitions 1, 2; the unit processing time uses the reported speeds).
--
--   Differences from the source:
--   - reading: Algorithm 3 with γ = q/(q−1) → q a real parameter with 1 < q; reason: Algorithm 3 is defined for 1 < q < ∞ (p. 17; q = 1 is a limit not covered by the algorithm)
--   - encoding: the allocation returned by Algorithm 1/3 (fractional) and its monotonicity → the randomized online algorithm alg1 / alg3 q (fractional allocation + independent rounding), whose expected loads are ∑_j x_ij p_j; reason: p. 16: under independent rounding the expected load equals the fractional load, so the two monotonicities coincide
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 11, p. 22

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 11 (Two-Sided Monotonicity, corresponding to Lemma 4)** (Wang, Xu and Zhang, *Online
Selfish Load Balancing*, arXiv:2412.20711v3, Lemma 11, p. 22). The allocation returned by
Algorithm 3 is both machine-side and job-side monotone.

**Formalization Note.** For every `1 < q < ∞` (where Algorithm 3 is defined) and every number `m`
of machines. `alg3 q` is Algorithm 3 with independent rounding, so expected loads are
`∑_j x_ij p_j`. Machine-side monotonicity is for every increase of a positive reported speed;
job-side monotonicity uses the reported speeds in `∑_i x_ij / b_i`. -/
theorem lemma_11 (q : ℝ) (hq : 1 < q) {m : ℕ} :
    MachineMonotone (alg3 (m := m) q) ∧ JobMonotone (alg3 (m := m) q) := by sorry

end OnlineSelfishLB
