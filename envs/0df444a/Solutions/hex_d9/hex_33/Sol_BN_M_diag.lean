-- Prove2me | solution 1 for BN.M_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:19:20.420687+00:00
-- url     : https://prove2.me/submissions/6d5cff1f-c718-4193-9603-09da90223cda

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_bc.hex_f5.Thm_BN_vecMulVec_sub_single_diag
import Theorems.hex_aa.hex_1e.Thm_BN_M_apply
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (X : Matrix n n ℝ) (a : n) :
    M X a a =
      X a a ^ 2 +
        ∑ q, (if a < q ∧ X a q < 0 then X a q ^ 2 else 0) +
          ∑ u, (if u < a ∧ X u a < 0 then X u a ^ 2 else 0) := by
  rw [M_apply]
  have hdecomp (u v : n) :
      laplacianCoeff X u v * vecMulVec (e u - e v) (e u - e v) a a =
        (if u = a ∧ a < v ∧ X a v < 0 then X a v ^ 2 else 0) +
          (if v = a ∧ u < a ∧ X u a < 0 then X u a ^ 2 else 0) := by
    unfold laplacianCoeff
    rw [vecMulVec_sub_single_diag]
    by_cases huv : u = v
    · subst huv
      have h1 : ¬ (u = a ∧ a < u ∧ X a u < 0) := by
        rintro ⟨rfl, hlt, _⟩
        exact lt_irrefl _ hlt
      have h2 : ¬ (u = a ∧ u < a ∧ X u a < 0) := by
        rintro ⟨rfl, hlt, _⟩
        exact lt_irrefl _ hlt
      simp [h1, h2]
    · simp only [huv, ite_false]
      by_cases hau : a = u
      · subst hau
        have hva : ¬ v = a := fun h => huv h.symm
        simp [hva]
      · by_cases hav : a = v
        · subst hav
          have hua : ¬ u = a := huv
          simp [hua]
        · have : ¬ (a = u ∨ a = v) := not_or.mpr ⟨hau, hav⟩
          simp [this, Ne.symm hau, Ne.symm hav]
  simp_rw [hdecomp, sum_add_distrib]
  have hs1 :
      ∑ u, ∑ v, (if u = a ∧ a < v ∧ X a v < 0 then X a v ^ 2 else 0) =
        ∑ v, (if a < v ∧ X a v < 0 then X a v ^ 2 else 0) := by
    simp [ite_and, sum_ite_eq']
  have hs2 :
      ∑ u, ∑ v, (if v = a ∧ u < a ∧ X u a < 0 then X u a ^ 2 else 0) =
        ∑ u, (if u < a ∧ X u a < 0 then X u a ^ 2 else 0) := by
    rw [sum_comm]
    simp [ite_and, sum_ite_eq']
  rw [hs1, hs2]
  ring
end BN
