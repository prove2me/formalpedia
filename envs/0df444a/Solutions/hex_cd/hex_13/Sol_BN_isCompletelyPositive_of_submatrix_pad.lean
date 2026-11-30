-- Prove2me | solution 1 for BN.isCompletelyPositive_of_submatrix_pad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:05:26.550839+00:00
-- url     : https://prove2.me/submissions/03ac912f-eea0-44f4-b0ba-19c55b72230a

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_59.hex_c3.Thm_BN_isCompletelyPositive_iff_exists_mul_transpose
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero


attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution {ι n : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {D : Matrix ι ι ℝ} {e : ι → n}
    (he : Function.Injective e)
    (hCD : ∀ a b, C (e a) (e b) = D a b)
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, C i j = 0)
    (hC : C.IsSymm) (hD : IsCompletelyPositive D) :
    IsCompletelyPositive C := by
  obtain ⟨r, A, hA, rfl⟩ := isCompletelyPositive_iff_exists_mul_transpose.1 hD
  let A' : Matrix n (Fin r) ℝ := fun i k => ∑ a : ι, if e a = i then A a k else 0
  refine isCompletelyPositive_iff_exists_mul_transpose.2 ⟨r, A', ?nn, ?eq⟩
  · intro i k
    exact Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact hA a k
      · exact le_rfl
  · ext i j
    have hite (a b : ι) (k : Fin r) :
        (if e a = i then A a k else 0) * (if e b = j then A b k else 0) =
          if e a = i ∧ e b = j then A a k * A b k else 0 := by
      split_ifs <;> simp_all
    have hsum :
        ∑ k : Fin r,
            (∑ a : ι, if e a = i then A a k else 0) *
              (∑ b : ι, if e b = j then A b k else 0) =
          ∑ a : ι, ∑ b : ι,
            if e a = i ∧ e b = j then (A * Aᵀ) a b else 0 := by
      simp_rw [Finset.sum_mul_sum, hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [mul_apply, transpose_apply]
    change C i j = (A' * A'ᵀ) i j
    have hAT : (A' * A'ᵀ) i j = ∑ k : Fin r, A' i k * A' j k := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hAT]
    simp only [A']
    rw [hsum]
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, ha⟩ := hi
      by_cases hj : ∃ b, e b = j
      · obtain ⟨b, hb⟩ := hj
        rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
        · rw [← ha, ← hb, hCD]
          simp
        · intro b' hb'
          have : e b' ≠ j := fun h => hb' (he (h.trans hb.symm))
          simp [this]
        · intro a' ha'
          have : e a' ≠ i := fun h => ha' (he (h.trans ha.symm))
          simp [this]
      · have hz : ∀ a' b' : ι, ¬ (e a' = i ∧ e b' = j) := by
          intro a' b' ⟨_, hb'⟩
          exact hj ⟨b', hb'⟩
        simp [hz]
        have hj' : j ∉ Set.range e := by
          simpa [Set.mem_range] using hj
        exact (hC.apply i j).symm ▸ hzero j hj' i
    · have hz : ∀ a' b' : ι, ¬ (e a' = i ∧ e b' = j) := by
        intro a' b' ⟨ha', _⟩
        exact hi ⟨a', ha'⟩
      simp [hz]
      have hi' : i ∉ Set.range e := by
        simpa [Set.mem_range] using hi
      exact hzero i hi' j
end BN
