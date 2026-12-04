-- Prove2me | Theorems.hex_00.hex_9b.Thm_PositivityTheory_CW_EigenOrthogonalForm_inner_eq_zero_of_eig
-- name    : PositivityTheory.CW.EigenOrthogonalForm.inner_eq_zero_of_eig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:57.835301+00:00
-- url     : https://prove2.me/theorems/009b8c3d-e9f5-5e70-af0d-ba5c8fee70f8
-- title:
--   Eigen Orthogonal Form: inner eq zero of eig
-- statement:
--   The Eigen Orthogonal Form construction uses the inner eq zero of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L20-L27

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_60.hex_b0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SeminormApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary adjSign)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.EigenOrthogonalForm
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.EigenOrthogonalForm.inner_eq_zero_of_eig (hu : IsInfUnitary ε E) {μ μ' : ℝ} (hne : μ ≠ μ') {v y : V}
    (hv : casimirK ε E v = (μ : ℂ) • v) (hy : casimirK ε E y = (μ' : ℂ) • y) : ⟪v, y⟫_ℂ = 0 := by sorry
