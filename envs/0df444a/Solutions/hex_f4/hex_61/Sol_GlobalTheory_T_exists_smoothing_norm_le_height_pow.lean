-- Prove2me | solution 1 for GlobalTheory.T.exists_smoothing_norm_le_height_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:42:37.407434+00:00
-- url     : https://prove2.me/submissions/309e5424-5936-4ed1-be66-085c9e894102

import Mathlib
import Definitions.hex_8f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponent
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponentStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_b3.hex_bf.Thm_GlobalTheory_AutGrowth_smoothing_growth_exponent
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] (α : Lie E a → ℂ), IsTest (invSet E a) α → ∀ (f : GA E a → ℂ) (C : ℝ) (N : ℕ), (∀ y, ‖f (infGL E a y)‖ ≤ C * height y ^ N) → ∃ C' : ℝ, ∀ y, ‖smoothing ν α f (infGL E a y)‖ ≤ C' * height y ^ N := by
  first | exact @GlobalTheory.AutGrowth.smoothing_growth_exponent | exact GlobalTheory.AutGrowth.smoothing_growth_exponent | (intros; apply GlobalTheory.AutGrowth.smoothing_growth_exponent <;> assumption)
end _root_.GlobalTheory.T
