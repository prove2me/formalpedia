-- Prove2me | solution 1 for ColomboGeneralK2.Odd.eq_intervalOrderEmb_of_not_hasAdjacentGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:38.365516+00:00
-- url     : https://prove2.me/submissions/b3653e43-f803-49a6-a685-cf6b0fdd59d7

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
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
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (hgap : ¬ HasAdjacentGap e) :
    ∃ (start : Nat) (h : start + (k + 1) ≤ n),
      e = intervalOrderEmb start h := by
  have hstep (i : Fin k) :
      (e i.succ : Nat) = (e i.castSucc : Nat) + 1 := by
    have hlo : (e i.castSucc : Nat) + 1 ≤ (e i.succ : Nat) := by
      have := e.strictMono (Fin.castSucc_lt_succ (i := i))
      exact this
    have hhi : (e i.succ : Nat) ≤ (e i.castSucc : Nat) + 1 := by
      exact le_of_not_gt (fun h ↦ hgap ⟨i, h⟩)
    omega
  have hval (i : Fin (k + 1)) :
      (e i : Nat) = (e 0 : Nat) + (i : Nat) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
        calc
          (e i.succ : Nat) = (e i.castSucc : Nat) + 1 := hstep i
          _ = ((e 0 : Nat) + (i.castSucc : Nat)) + 1 := by rw [ih]
          _ = (e 0 : Nat) + (i.succ : Nat) := by
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega
  let start : Nat := (e 0 : Nat)
  have hbound : start + (k + 1) ≤ n := by
    have hlast := (e (Fin.last k)).isLt
    rw [hval] at hlast
    change start + (k + 1) ≤ n
    change start + k < n at hlast
    omega
  refine ⟨start, hbound, ?_⟩
  ext i
  rw [intervalOrderEmb_val, hval]
end ColomboGeneralK2.Odd
