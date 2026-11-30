-- Prove2me | solution 1 for BN.elimSchurR_eq_woodbury
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:52:57.995628+00:00
-- url     : https://prove2.me/submissions/e840b095-565f-4e5e-8682-e48d225b821c

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_6c.hex_7e.Thm_BN_schurComplement_woodbury
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_17.hex_3c.Thm_BN_configLEE_isUnit
import Theorems.hex_d0.hex_b5.Thm_BN_configLET_eq_transpose
import Theorems.hex_a1.hex_54.Thm_BN_configLEE_nonsing_inv_mul
import Theorems.hex_0b.hex_b9.Thm_BN_isUnit_one_add_configFE_conj
import Theorems.hex_d2.hex_46.Thm_BN_elimEE_eq_LEE_add_FE
import Theorems.hex_6d.hex_b5.Thm_BN_elimTT_eq_LTT_add_FT_FT
import Theorems.hex_a4.hex_68.Thm_BN_elimEE_nonsing_inv_mul
import Theorems.hex_29.hex_eb.Thm_BN_elimEE_mul_nonsing_inv
import Theorems.hex_66.hex_64.Thm_BN_configLEE_inv_transpose
import Theorems.hex_7d.hex_d7.Thm_BN_configTE_elim_factor
import Theorems.hex_a9.hex_a1.Thm_BN_configET_elim_factor
import Theorems.hex_41.hex_cb.Thm_BN_schur_prod_expand
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (hγ : 0 < configγ s t ρ x) :
    elimSchurR s t ρ x =
      configLred s t ρ x hs hρ hγ +
        configU s t ρ x hs hρ hγ *
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
              (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x)⁻¹ *
          (configU s t ρ x hs hρ hγ)ᵀ := by
  set Z := configLTE s t ρ x * (configLEE s t ρ x)⁻¹
  set Z' := (configLEE s t ρ x)⁻¹ * configLET s t ρ x
  set U := configU s t ρ x hs hρ hγ
  set EE := elimEE s t ρ x
  have hTE : elimTE s t ρ x = Z * EE + U * (configFE s t ρ x)ᵀ := by
    simpa [Z, EE, U, Matrix.mul_assoc] using
      (configTE_elim_factor s t ρ x hs ht hρ hx hγ).symm
  have hET : elimET s t ρ x = EE * Z' + configFE s t ρ x * Uᵀ := by
    simpa [Z', EE, U, Matrix.mul_assoc] using
      (configET_elim_factor s t ρ x hs ht hρ hx hγ).symm
  have hprod :
      elimTE s t ρ x * EE⁻¹ * elimET s t ρ x =
        Z * EE * Z' + Z * configFE s t ρ x * Uᵀ + U * (configFE s t ρ x)ᵀ * Z' +
          U * (configFE s t ρ x)ᵀ * EE⁻¹ * configFE s t ρ x * Uᵀ := by
    rw [hTE, hET]
    exact schur_prod_expand Z EE U (configFE s t ρ x) Z'
      (elimEE_nonsing_inv_mul s t ρ x hs ht hρ hx)
      (elimEE_mul_nonsing_inv s t ρ x hs ht hρ hx)
  have hLred :
      configLTT s t ρ x =
        configLred s t ρ x hs hρ hγ + Z * configLET s t ρ x := by
    simp [configLred, Z, sub_add_cancel]
  have hFT : configFT s t ρ x = U + Z * configFE s t ρ x := by
    simp [configU, U, Z, sub_add_cancel]
  have hTT : elimTT s t ρ x =
      configLred s t ρ x hs hρ hγ + U * Uᵀ + Z * EE * Z' +
        U * (configFE s t ρ x)ᵀ * Z' + Z * configFE s t ρ x * Uᵀ := by
    rw [elimTT_eq_LTT_add_FT_FT s t ρ x hs ht hρ hx, hLred, hFT]
    simp only [EE]
    rw [elimEE_eq_LEE_add_FE s t ρ x hs ht hρ hx]
    simp only [Z, Z', U, transpose_add, transpose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, configLEE_inv_transpose s t ρ x hs hρ hγ,
      configLET_eq_transpose]
    have hInv :
        (configLEE s t ρ x)⁻¹ *
            (configLEE s t ρ x * ((configLEE s t ρ x)⁻¹ * (configLTE s t ρ x)ᵀ)) =
          (configLEE s t ρ x)⁻¹ * (configLTE s t ρ x)ᵀ := by
      rw [← Matrix.mul_assoc (configLEE s t ρ x)⁻¹, 
        configLEE_nonsing_inv_mul s t ρ x hs hρ hγ, Matrix.one_mul]
    rw [hInv]
    abel
  simp only [elimSchurR, EE]
  rw [hTT, hprod]
  have hcancel :
      configLred s t ρ x hs hρ hγ + U * Uᵀ + Z * EE * Z' +
          U * (configFE s t ρ x)ᵀ * Z' + Z * configFE s t ρ x * Uᵀ -
          (Z * EE * Z' + Z * configFE s t ρ x * Uᵀ +
            U * (configFE s t ρ x)ᵀ * Z' +
            U * (configFE s t ρ x)ᵀ * EE⁻¹ * configFE s t ρ x * Uᵀ) =
        configLred s t ρ x hs hρ hγ + U * Uᵀ -
          U * (configFE s t ρ x)ᵀ * EE⁻¹ * configFE s t ρ x * Uᵀ := by
    abel
  rw [hcancel]
  simp only [U, EE]
  rw [elimEE_eq_LEE_add_FE s t ρ x hs ht hρ hx]
  exact schurComplement_woodbury (configLEE s t ρ x)
    (configLred s t ρ x hs hρ hγ) (configFE s t ρ x)
    (configU s t ρ x hs hρ hγ) (configLEE_isUnit s t ρ x hs hρ hγ)
    (isUnit_one_add_configFE_conj s t ρ x hs hρ hγ)
end BN
