-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.pairRowFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:38:08.706492+00:00
-- url     : https://prove2.me/submissions/bed1a0bc-c58e-4117-a4ee-49b2e7df1fe7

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
theorem _root_.solution (n : Nat) (i : Fin (n + 2)) :
    pairRowFrameIndex n ((pairSumEquiv n).symm i) = qRow n i := by
  rcases h : (pairSumEquiv n).symm i with x | x
  · have hi : i = pairSumEquiv n (Sum.inl x) := by
      rw [← h]
      simp
    subst i
    fin_cases x
    · have harg : pairSumEquiv n (Sum.inl (0 : Fin 2)) = 0 := by
        apply Fin.ext; simp [pairSumEquiv]
      change 0 = qRow n (pairSumEquiv n (Sum.inl (0 : Fin 2)))
      rw [harg, qRow_zero]
    · have harg : pairSumEquiv n (Sum.inl (1 : Fin 2)) = 1 := by
        apply Fin.ext; simp [pairSumEquiv]
      change Fin.last (n + 1) = qRow n (pairSumEquiv n (Sum.inl (1 : Fin 2)))
      rw [harg, qRow_one]
  · have hi : i = pairSumEquiv n (Sum.inr x) := by
      rw [← h]
      simp
    subst i
    change ⟨(x : Nat) + 1, by omega⟩ = qRow n (pairSumEquiv n (Sum.inr x))
    have harg : pairSumEquiv n (Sum.inr x) = ⟨(x : Nat) + 2, by omega⟩ := by
      apply Fin.ext
      simp [pairSumEquiv]
    rw [harg, qRow_addTwo]
end ColomboGeneralK2.OddPlucker
