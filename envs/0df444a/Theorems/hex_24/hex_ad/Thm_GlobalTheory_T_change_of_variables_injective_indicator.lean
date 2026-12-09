-- Prove2me | Theorems.hex_24.hex_ad.Thm_GlobalTheory_T_change_of_variables_injective_indicator
-- name    : GlobalTheory.T.change_of_variables_injective_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:14:38.823651+00:00
-- url     : https://prove2.me/theorems/24ad0748-163c-5dbd-97ce-8108db16299a
-- title:
--   T: change of variables injective indicator
-- statement:
--   The T construction uses the change of variables injective indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChangeOfVariablesInjectiveIndicatorStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChangeOfVariablesInjectiveIndicatorStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicator
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_c2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicatorStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.change_of_variables_injective_indicator : ∀ (d : ℕ) (g h : (Fin d → ℂ) → Fin d → ℂ) (g' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : Set (Fin d → ℂ)) (F φ K : (Fin d → ℂ) → ℝ), MeasurableSet s → (∀ x ∈ s, HasFDerivWithinAt g (g' x) s x) → Set.InjOn g s → (∀ x ∈ s, h (g x) = x) → (∀ x ∈ s, (g' x).det ≠ 0) → (∀ x, x ∉ s → F x = 0) → K = (g '' s).indicator (fun w => F (h w) * |(g' (h w)).det|⁻¹) → ∫ x, φ (g x) * F x = ∫ w, φ w * K w := by sorry
