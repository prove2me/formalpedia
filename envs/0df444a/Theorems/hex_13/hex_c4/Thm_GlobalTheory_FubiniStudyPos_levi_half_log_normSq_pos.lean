-- Prove2me | Theorems.hex_13.hex_c4.Thm_GlobalTheory_FubiniStudyPos_levi_half_log_normSq_pos
-- name    : GlobalTheory.FubiniStudyPos.levi_half_log_normSq_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:16.890668+00:00
-- url     : https://prove2.me/theorems/13c40942-76d4-5ce6-bd6f-6ca3dc78541d
-- title:
--   Fubini Study Pos: levi half log norm Sq pos
-- statement:
--   The Fubini Study Pos construction uses the levi half log norm Sq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogNormPositive.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogNormPositive.lean#L16-L59

import Mathlib
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_f9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.L2DbarEstimates
open scoped Matrix
open GlobalTheory GlobalTheory.FubiniStudyPos

theorem GlobalTheory.FubiniStudyPos.levi_half_log_normSq_pos : ∀ (n N : ℕ) (G : (Fin n → ℂ) → Fin N → ℂ) (z : Fin n → ℂ),
    (∀ i, AnalyticAt ℂ (fun y => G y i) z) → G z ≠ 0 → ∀ w : Fin n → ℂ,
    fderiv ℂ G z w ∉ Submodule.span ℂ {G z} →
    0 < levi (fun y => (1 / 2 : ℝ) * Real.log (∑ i, ‖G y i‖ ^ 2)) z w := by sorry
