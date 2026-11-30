-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.openKnot_lt_z_of_lt_mergeOpenIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:34.881314+00:00
-- url     : https://prove2.me/submissions/7d983d72-c0c0-4a75-9e6e-5dce784c7f22

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution
    (i : Fin (4 * m - 2)) (q : Fin (2 * m))
    (hi : (i : Nat) < m - 1 + (q : Nat)) :
    D.openKnot i < D.z q := by
  unfold openKnot
  by_cases hA : (i : Nat) < m - 1
  · simp only [dif_pos hA]
    exact D.leftAnchor_lt q
  · simp only [dif_neg hA]
    have hZ : (i : Nat) < 3 * m - 1 := by
      have hq := q.isLt
      omega
    simp only [dif_pos hZ]
    apply D.z_strict
    change (i : Nat) - (m - 1) < (q : Nat)
    omega
end ColomboGeneralK2.Odd.TwoFanData
