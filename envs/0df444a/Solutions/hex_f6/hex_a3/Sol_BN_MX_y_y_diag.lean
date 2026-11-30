-- Prove2me | solution 1 for BN.MX_y_y_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:29.364102+00:00
-- url     : https://prove2.me/submissions/5acf4182-30b2-494d-93d8-35705f21a4c8

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_86.hex_1b.Thm_BN_Xconfig_y_y
import Theorems.hex_82.hex_dc.Thm_BN_configIdx_cases
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_d9.hex_33.Thm_BN_M_diag
import Theorems.hex_b2.hex_4c.Thm_BN_Xconfig_z0_y_nonneg
import Theorems.hex_8f.hex_42.Thm_BN_Xconfig_z_y
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_03.hex_ed.Thm_BN_idxZ0_lt_idxY
import Theorems.hex_bd.hex_d5.Thm_BN_idxZ_lt_idxY
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e9.hex_4d.Thm_BN_sum_configIdx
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (j : Fin p) :
    M (Xconfig s t ρ x) (idxY j) (idxY j) =
      ρ j * ρ j * (1 + x j * x j) ^ 2 +
        ∑ i, s i * ρ j * truncSq (t i) (x j) := by
  rw [M_diag, Xconfig_y_y]
  have hX : (Real.sqrt (ρ j) * Real.sqrt (ρ j) * (x j * x j + 1)) ^ 2 =
      ρ j * ρ j * (1 + x j * x j) ^ 2 := by
    rw [Real.mul_self_sqrt (hρ j).le, mul_pow]; ring
  rw [hX]
  have hup : ∑ q : ConfigIdx k p,
      (if idxY (k := k) j < q ∧ Xconfig s t ρ x (idxY j) q < 0 then
        Xconfig s t ρ x (idxY j) q ^ 2 else 0) = 0 := by
    refine Fintype.sum_eq_zero _ fun q => ?_
    refine configIdx_cases (p := p)
      (P := fun q =>
        (if idxY (k := k) j < q ∧ Xconfig s t ρ x (idxY j) q < 0 then
          Xconfig s t ρ x (idxY j) q ^ 2 else 0) = 0) q ?_ ?_ ?_
    · simp [not_lt.mpr (idxZ0_lt_idxY (k := k) j).le]
    · intro i
      simp [not_lt.mpr (idxZ_lt_idxY (p := p) i j).le]
    · intro ℓ
      have hnn : 0 ≤ Xconfig s t ρ x (idxY (k := k) j) (idxY ℓ) := by
        rw [Xconfig_y_y]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_nonneg (mul_nonneg (hx j) (hx ℓ)) zero_le_one)
      simp [not_lt.mpr hnn]
  have hlow : ∑ u : ConfigIdx k p,
      (if u < idxY (k := k) j ∧ Xconfig s t ρ x u (idxY j) < 0 then
        Xconfig s t ρ x u (idxY j) ^ 2 else 0) =
      ∑ i, s i * ρ j * truncSq (t i) (x j) := by
    rw [sum_configIdx]
    have hz0 : (if idxZ0 < idxY (k := k) j ∧
        Xconfig s t ρ x idxZ0 (idxY j) < 0 then
          Xconfig s t ρ x idxZ0 (idxY j) ^ 2 else 0) = 0 := by
      simp [not_lt.mpr (Xconfig_z0_y_nonneg s t ρ x hx j)]
    have hz : ∑ i : Fin k,
        (if idxZ (p := p) i < idxY (k := k) j ∧
            Xconfig s t ρ x (idxZ i) (idxY j) < 0 then
          Xconfig s t ρ x (idxZ i) (idxY j) ^ 2 else 0) =
        ∑ i, s i * ρ j * truncSq (t i) (x j) := by
      refine Fintype.sum_congr _ _ fun i => ?_
      simp only [idxZ_lt_idxY (p := p), true_and, Xconfig_z_y, truncSq]
      have hc : 0 < Real.sqrt (s i) * Real.sqrt (ρ j) :=
        mul_pos (Real.sqrt_pos.mpr (hs i)) (Real.sqrt_pos.mpr (hρ j))
      by_cases htx : t i < x j
      · have hneg : Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) < 0 :=
          mul_neg_of_pos_of_neg hc (sub_neg.mpr htx)
        have hmax : max (x j - t i) 0 = x j - t i :=
          max_eq_left (sub_nonneg.mpr htx.le)
        rw [if_pos hneg]
        simp only [hmax, mul_pow, Real.sq_sqrt (hs i).le, Real.sq_sqrt (hρ j).le]
        ring
      · have hnn : ¬ Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) < 0 :=
          not_lt.mpr (mul_nonneg hc.le (sub_nonneg.mpr (le_of_not_gt htx)))
        have hmax : max (x j - t i) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt htx))
        simp [hnn, hmax]
    have hy : ∑ ℓ : Fin p,
        (if idxY (k := k) ℓ < idxY j ∧
            Xconfig s t ρ x (idxY ℓ) (idxY j) < 0 then
          Xconfig s t ρ x (idxY ℓ) (idxY j) ^ 2 else 0) = 0 := by
      refine Fintype.sum_eq_zero _ fun ℓ => ?_
      have hnn : 0 ≤ Xconfig s t ρ x (idxY (k := k) ℓ) (idxY j) := by
        rw [Xconfig_y_y]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (add_nonneg (mul_nonneg (hx ℓ) (hx j)) zero_le_one)
      simp [not_lt.mpr hnn]
    simp [hz0, hz, hy]
  rw [hup, hlow, add_zero]
end BN
