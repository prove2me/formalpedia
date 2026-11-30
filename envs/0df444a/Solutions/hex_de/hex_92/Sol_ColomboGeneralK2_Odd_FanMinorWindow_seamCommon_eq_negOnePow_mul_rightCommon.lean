-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_negOnePow_mul_rightCommon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:44.534072+00:00
-- url     : https://prove2.me/submissions/9fb15e20-7582-4584-a2bb-feeab3d379f2

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_3d.hex_03.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_prod_Ico
import Theorems.hex_a1.hex_75.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRightCommon_eq_prod_Ico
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
    (hq0 : 0 < W.q) (_hq : W.q ≤ m - 1) (y : ℝ) :
    W.seamCommon hq0 y = (-1 : ℝ) ^ (m - W.q - 1) *
      W.seamRightCommon hq0 y := by
  rw [W.seamCommon_eq_prod_Ico hq0, W.seamRightCommon_eq_prod_Ico hq0]
  simp_rw [show ∀ h : Nat, y - W.seamKnot (h + 1) =
      -(W.seamKnot (h + 1) - y) by intro h; ring]
  rw [Finset.prod_neg]
  simp only [Nat.card_Ico]
  have hm := D.hm
  have hcount : (m - 2) - (W.q - 1) = m - W.q - 1 := by omega
  rw [hcount]
end ColomboGeneralK2.Odd.FanMinorWindow
