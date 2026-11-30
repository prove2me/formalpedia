-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamColumnScale_eq_sign_mul_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:20.004811+00:00
-- url     : https://prove2.me/submissions/cb6a644a-b49b-4d8e-8ff3-3cc78b941fe2

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_de.hex_92.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_negOnePow_mul_rightCommon
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) (t : Fin W.q) :
    W.seamColumnScale hq0 t =
      (if (t : Nat) < W.b then (-1 : ℝ) ^ (W.q - 1) else 1) *
        W.seamPositiveScale hq0 t := by
  unfold seamColumnScale seamPositiveScale
  by_cases ht : (t : Nat) < W.b
  · simp only [if_pos ht]
    rw [W.seamCommon_eq_negOnePow_mul_rightCommon hq0 hq]
    have hsign : (-1 : ℝ) ^ (m - 2) * (-1 : ℝ) ^ (m - W.q - 1) =
        (-1 : ℝ) ^ (W.q - 1) := by
      rw [← pow_add]
      have hexp : (m - 2) + (m - W.q - 1) =
          (W.q - 1) + 2 * (m - W.q - 1) := by
        have hm := D.hm
        omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (m - 2) *
          ((-1 : ℝ) ^ (m - W.q - 1) * W.seamRightCommon hq0 (W.seamPoints t)) =
          ((-1 : ℝ) ^ (m - 2) * (-1 : ℝ) ^ (m - W.q - 1)) *
            W.seamRightCommon hq0 (W.seamPoints t) := by ring
      _ = _ := by rw [hsign]
  · simp [ht]
end ColomboGeneralK2.Odd.FanMinorWindow
