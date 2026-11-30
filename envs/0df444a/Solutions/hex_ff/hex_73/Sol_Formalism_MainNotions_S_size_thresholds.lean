-- Prove2me | solution 1 for Formalism.MainNotions.S.size_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:06.222598+00:00
-- url     : https://prove2.me/submissions/48e9bcd9-d2b4-4a40-915d-6f5f7ba864da

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.S
theorem _root_.solution (c c7 C0 : ℝ) (hc : 0 < c) (hc7 : 0 < c7) (hC0 : 1 ≤ C0) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ y : ℝ, Y0 ≤ y →
      (2 * C0 + 2) * Real.exp (-(c * y ^ 8)) ≤ Real.exp (-(2 * y)) ∧ y ≤ c7 * (8 * (c * y ^ 8)) := by
  set A : ℝ := Real.log (2 * C0 + 2) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by linarith)
  refine ⟨max 1 (max ((2 + A) / c) (1 / (8 * c7 * c))), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : (2 + A) / c ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy3 : 1 / (8 * c7 * c) ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy2' : 2 + A ≤ c * y := by
    rw [div_le_iff₀ hc] at hy2; linarith
  have hy3' : 1 ≤ 8 * c7 * c * y := by
    rw [div_le_iff₀ (by positivity)] at hy3; linarith
  have hp : y ^ 2 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy0 : 0 ≤ y := by linarith
  constructor
  · have h1 : 2 * C0 + 2 = Real.exp A := (Real.exp_log (by linarith)).symm
    rw [h1, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h2 : (2 + A) * y ≤ c * y ^ 2 := by nlinarith
    have h3 : c * y ^ 2 ≤ c * y ^ 8 := mul_le_mul_of_nonneg_left hp hc.le
    nlinarith
  · have h2 : y ≤ 8 * c7 * c * y ^ 2 := by nlinarith
    have h3 : 8 * c7 * c * y ^ 2 ≤ 8 * c7 * c * y ^ 8 := mul_le_mul_of_nonneg_left hp (by positivity)
    linarith
end Formalism.MainNotions.S
