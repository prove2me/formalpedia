-- Prove2me | solution 1 for BN.configLEE_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:13:51.994173+00:00
-- url     : https://prove2.me/submissions/1d0a0eee-3776-46b6-8feb-1e98681eff0c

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
import Theorems.hex_1d.hex_36.Thm_BN_configLEE_none_some
import Theorems.hex_4c.hex_c5.Thm_BN_configLEE_some_some
import Theorems.hex_be.hex_81.Thm_BN_configLEE_mulVec_w
import Theorems.hex_5d.hex_60.Thm_BN_mul_vecMulVec
import Theorems.hex_50.hex_ab.Thm_BN_configLEE_mul_invDiag_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    (configLEE s t ρ x)⁻¹ =
      configLEE_invDiag s t ρ x +
        (configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x) := by
  refine Matrix.inv_eq_right_inv ?_
  have hγne : configγ s t ρ x ≠ 0 := hγ.ne'
  have hw := configLEE_mulVec_w s t ρ x hs hρ
  have hprod :
      configLEE s t ρ x *
          (configLEE_invDiag s t ρ x +
            (configγ s t ρ x)⁻¹ • vecMulVec (configW t ρ x) (configW t ρ x)) =
        configLEE s t ρ x * configLEE_invDiag s t ρ x +
          (configγ s t ρ x)⁻¹ •
            vecMulVec (configLEE s t ρ x *ᵥ configW t ρ x) (configW t ρ x) := by
    simp only [mul_add, Matrix.mul_smul, mul_vecMulVec]
  rw [hprod, hw]
  ext a b
  cases a with
  | none =>
    cases b with
    | none =>
      have hL : (configLEE s t ρ x * configLEE_invDiag s t ρ x) none none = 0 :=
        configLEE_mul_invDiag_apply s t ρ x none none
      have hR :
          ((configγ s t ρ x)⁻¹ •
              vecMulVec
                (fun a : Option (Fin k) =>
                  if a = none then configγ s t ρ x else 0)
                (configW t ρ x)) none none =
            (configγ s t ρ x)⁻¹ * configγ s t ρ x := by
        simp [vecMulVec_apply, configW]
      simp [Matrix.add_apply, hL, hR, one_apply]
      field_simp [hγne]
    | some j =>
      have hL : (configLEE s t ρ x * configLEE_invDiag s t ρ x) none (some j) =
          -s j * (s j * configD t ρ x j)⁻¹ := by
        rw [configLEE_mul_invDiag_apply]
        simp [configLEE_none_some]
      have hR :
          ((configγ s t ρ x)⁻¹ •
              vecMulVec
                (fun a : Option (Fin k) =>
                  if a = none then configγ s t ρ x else 0)
                (configW t ρ x)) none (some j) =
            (configγ s t ρ x)⁻¹ * configγ s t ρ x * (configD t ρ x j)⁻¹ := by
        simp [vecMulVec_apply, configW]
        ring
      have hd : configD t ρ x j ≠ 0 := (configD_pos t hρ x j).ne'
      have hsj : s j ≠ 0 := (hs j).ne'
      simp [Matrix.add_apply, hL, hR, one_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hγne, one_mul]
      field_simp [hsj, hd]
      ring
  | some i =>
    cases b with
    | none =>
      have hL : (configLEE s t ρ x * configLEE_invDiag s t ρ x) (some i) none = 0 :=
        configLEE_mul_invDiag_apply s t ρ x (some i) none
      have hR :
          ((configγ s t ρ x)⁻¹ •
              vecMulVec
                (fun a : Option (Fin k) =>
                  if a = none then configγ s t ρ x else 0)
                (configW t ρ x)) (some i) none = 0 := by
        simp [vecMulVec_apply]
      simp [Matrix.add_apply, hL, hR, one_apply]
    | some j =>
      have hL : (configLEE s t ρ x * configLEE_invDiag s t ρ x) (some i) (some j) =
          (if i = j then s i * configD t ρ x i else 0) *
            (s j * configD t ρ x j)⁻¹ := by
        rw [configLEE_mul_invDiag_apply]
        simp [configLEE_some_some]
      have hR :
          ((configγ s t ρ x)⁻¹ •
              vecMulVec
                (fun a : Option (Fin k) =>
                  if a = none then configγ s t ρ x else 0)
                (configW t ρ x)) (some i) (some j) = 0 := by
        simp [vecMulVec_apply]
      have hdj : configD t ρ x j ≠ 0 := (configD_pos t hρ x j).ne'
      have hsj : s j ≠ 0 := (hs j).ne'
      simp [Matrix.add_apply, hL, hR, one_apply]
      by_cases hij : i = j
      · subst hij
        simp
        field_simp [hdj, hsj]
      · simp [hij]
end BN
