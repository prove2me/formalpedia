-- Prove2me | solution 1 for ColomboGeneralK2.Odd.bigRowGap_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:20.63465+00:00
-- url     : https://prove2.me/submissions/9463c85a-98b1-4ffb-88cd-b2902173aca3

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_d6.hex_95.Thm_ColomboGeneralK2_Odd_support_mem_of_entry_pos
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsub : ∀ t : Fin (n + 1),
      0 < A (rows t.succ) (cols t.castSucc))
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat)) :
    DiagonalSupported S
      ((Fin.succOrderEmb (n + 2)).comp (insertGapOrderEmb rows i hgap)) cols := by
  intro t
  apply support_mem_of_entry_pos S
  let full := insertGapOrderEmb rows i hgap
  by_cases hti : (t : Nat) < (i : Nat)
  · let u : Fin (n + 1) := ⟨t, by omega⟩
    have htcast : u.castSucc = t := by ext; rfl
    have hidx : (gapSlot i).succAbove u.succ = t.succ := by
      apply Fin.ext
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · change (t : Nat) + 1 < (i : Nat) + 1
        omega
    have hrow : full t.succ = rows u.succ := by
      rw [← hidx]
      exact insertGapOrderEmb_apply_succAbove rows i hgap u.succ
    change 0 < A (full t.succ) (cols t)
    rw [hrow, ← htcast]
    exact hsub u
  · by_cases htiEq : (t : Nat) = (i : Nat)
    · have ht : t = i.castSucc := by ext; exact htiEq
      subst t
      have hrow : full i.castSucc.succ = gapValue rows i hgap := by
        have hslot : i.castSucc.succ = gapSlot i := rfl
        rw [hslot, insertGapOrderEmb_apply_gapSlot]
      change 0 < A (full i.castSucc.succ) (cols i.castSucc)
      rw [hrow]
      apply S.entry_pos
      · exact le_trans (hsupp i.castSucc).1 (by
          change (rows i.castSucc : Nat) ≤ (gapValue rows i hgap : Nat)
          simp [gapValue])
      · exact le_trans (by
          change (gapValue rows i hgap : Nat) ≤ (rows i.succ : Nat)
          simp [gapValue]) (support_mem_of_entry_pos S (hsub i)).2
    · have hit : (i : Nat) < (t : Nat) := by omega
      have hidx : (gapSlot i).succAbove t = t.succ := by
        apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc]
        change (i : Nat) + 1 ≤ (t : Nat)
        omega
      have hrow : full t.succ = rows t := by
        rw [← hidx]
        exact insertGapOrderEmb_apply_succAbove rows i hgap t
      change 0 < A (full t.succ) (cols t)
      rw [hrow]
      exact hsupp.entry_pos t
end ColomboGeneralK2.Odd
