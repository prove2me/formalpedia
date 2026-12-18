-- Prove2me | Theorems.hex_22.hex_ed.Thm_ChoresWMMS_theorem_4
-- name    : ChoresWMMS.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:06.794051+00:00
-- url     : https://prove2.me/theorems/22edd97b-3342-5912-95c1-496cfc5b802f
-- title:
--   Theorem 4 — no ratio below 2 − ϵ is achievable in general
-- statement:
--   For every $0<\epsilon<1$ there is an instance (positive weights summing to 1 in decreasing order, nonnegative additive costs) in which, for every allocation $A$ and every $\beta<2-\epsilon$, $A$ is not $\beta$-WMMS.
--
--   Differences from the source:
--   - encoding: 'there is an instance' of the model of p. 5 → an instance on Fin n agents and Fin m items that is Valid (positive weights, nonnegative costs), Normalized (∑ w = 1) and has decreasing weights; 'no allocation better than ρ-WMMS' is NoAllocationBetterThan I ρ (for every allocation and every β < ρ, not β-WMMS); reason: the paper's model and wording; ∀ β < ρ is equivalent to ∀ β ∈ [1, ρ) since a β-WMMS allocation with β < 1 is 1-WMMS
-- source:
--   arXiv:2510.06581v2, Theorem 4, p. 15 (construction p. 16, proof Appendix C.1, pp. 32-34)

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

/-- Theorem 4 (arXiv:2510.06581v2, p. 15): for every `0 < ϵ < 1` there is an instance (positive
weights summing to `1` in decreasing order, nonnegative additive costs) for which no allocation is
better than `(2 − ϵ)`-WMMS. -/
theorem theorem_4 (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧ NoAllocationBetterThan I (2 - ϵ) := by sorry

end ChoresWMMS
