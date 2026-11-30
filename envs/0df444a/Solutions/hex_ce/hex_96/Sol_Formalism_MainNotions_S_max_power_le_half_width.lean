-- Prove2me | solution 1 for Formalism.MainNotions.S.max_power_le_half_width
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:54.547609+00:00
-- url     : https://prove2.me/submissions/1a80ea61-8678-49c3-ad21-7d0036a8dd1a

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
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_85.hex_43.Thm_Formalism_MainNotions_S_th_pos
import Theorems.hex_5d.hex_fd.Thm_Formalism_MainNotions_S_scL_XX
import Theorems.hex_ae.hex_04.Thm_Formalism_MainNotions_S_logx_le
import Theorems.hex_68.hex_f2.Thm_Formalism_MainNotions_S_permutedRowProductSplit
import Theorems.hex_bf.hex_13.Thm_Formalism_MainNotions_S_four_le_pow_hundred
import Theorems.hex_83.hex_80.Thm_Formalism_MainNotions_S_logk_le
import Theorems.hex_51.hex_9d.Thm_Formalism_MainNotions_S_scb_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (SzK : SizeK L) (SzW : SizeW L) (Cl : ℝ) (hCl0 : 0 < Cl) (h2 : 2 ≤ XX L)
    (h3 : 5 / szTh L ≤ XX L) (hCl : Cl ≤ XX L) :
    max ((D.R.k : ℝ) ^ Cl) (L.sc.b ^ (1 / 4 : ℝ)) ≤ L.sc.w'' D.R.n / 2 := by
  have hk : (0 : ℝ) < D.R.k := by have := five_le_k (D := D); linarith
  have hs : Real.sqrt L.sc.b = Real.exp (L.sc.L / 2) := by
    rw [scb_eq, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have half : Real.exp (L.sc.L / 2 - 1) ≤ L.sc.w'' D.R.n / 2 := by
    have a : Real.exp (L.sc.L / 2 - 1) ≤ Real.exp (L.sc.L / 2 - Real.log 2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_sub (L.sc.L / 2) (Real.log 2), Real.exp_log (by norm_num)] at a
    have b : Real.exp (L.sc.L / 2) / 2 ≤ L.sc.w'' D.R.n / 2 := by
      rw [← hs]; exact div_le_div_of_nonneg_right SzW (by norm_num)
    exact le_trans a b
  refine le_trans (max_le ?_ ?_) half
  · rw [Real.rpow_def_of_pos hk]
    apply Real.exp_le_exp.2
    have a := logk_le L SzK
    have b := logx_le L
    have c := pX_div (th_pos L) h2 h3
    have d := permutedRowProductSplit h2
    have e : Real.log (D.R.k : ℝ) ≤ XX L ^ 2 := by linarith
    have f : Real.log (D.R.k : ℝ) * Cl ≤ XX L ^ 2 * XX L :=
      mul_le_mul e hCl hCl0.le (by positivity)
    rw [scL_XX L]
    have g : XX L ^ 2 * XX L = XX L ^ 3 := by ring
    linarith
  · rw [scb_eq, ← Real.exp_mul]
    apply Real.exp_le_exp.2
    have := four_le_pow_hundred h2
    rw [scL_XX L]; linarith
end Formalism.MainNotions.S
