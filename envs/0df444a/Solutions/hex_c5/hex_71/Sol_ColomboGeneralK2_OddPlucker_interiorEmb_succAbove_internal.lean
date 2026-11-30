-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.interiorEmb_succAbove_internal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:14.179837+00:00
-- url     : https://prove2.me/submissions/0369d08f-538b-4327-8e24-7e7901ace581

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p)
    (hpLast : p < Fin.last (n + 2)) (i : Fin n) :
    interiorEmb n ((internalPos p hp0 hpLast).succAbove i) = commonColEmb p i := by
  apply Fin.ext
  change (((internalPos p hp0 hpLast).succAbove i : Fin (n + 1)) : Nat) + 1 =
    ((p.succAbove ⟨(i : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat)
  by_cases h : i.castSucc < internalPos p hp0 hpLast
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have hfull : (⟨(i : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc < p := by
      change (i : Nat) + 1 < (p : Nat)
      change (i : Nat) < (p : Nat) - 1 at h
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hfull]
    rfl
  · have hle : internalPos p hp0 hpLast ≤ i.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hfull : p ≤ (⟨(i : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc := by
      change (p : Nat) ≤ (i : Nat) + 1
      change (p : Nat) - 1 ≤ (i : Nat) at hle
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hfull]
    rfl
end ColomboGeneralK2.OddPlucker
