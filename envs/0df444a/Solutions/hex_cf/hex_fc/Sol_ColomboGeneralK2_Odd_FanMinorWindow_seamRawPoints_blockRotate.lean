-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamRawPoints_blockRotate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:50.267233+00:00
-- url     : https://prove2.me/submissions/afd5d41c-0e7b-4853-aca5-761f5aa07f47

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_2a.hex_b0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_right
import Theorems.hex_0b.hex_ef.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_left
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
theorem _root_.solution (W : FanMinorWindow D) (hq : 0 < W.q)
    (t : Fin W.q) : W.seamRawPoints (W.seamBlockRotate t) = W.seamPoints t := by
  by_cases ht : (t : Nat) < W.b
  · rw [W.seamBlockRotate_right hq t ht]
    unfold seamRawPoints seamPoints
    simp only [dif_pos ht, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 2
    omega
  · have htb : W.b ≤ (t : Nat) := Nat.le_of_not_gt ht
    rw [W.seamBlockRotate_left hq t htb]
    unfold seamRawPoints seamPoints
    simp only [dif_neg ht, Fin.val_castAdd]
    rw [dif_pos (by
      have ht' := t.isLt
      change (t : Nat) < W.ell + W.b at ht'
      omega)]
end ColomboGeneralK2.Odd.FanMinorWindow
