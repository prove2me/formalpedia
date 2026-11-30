-- Prove2me | Theorems.hex_48.hex_8c.Thm_BN_one_sub_transpose_mul_inv_mul
-- name    : BN.one_sub_transpose_mul_inv_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:23:44.105295+00:00
-- url     : https://prove2.me/theorems/488c26c9-47c6-568b-8bc8-5af56f902cf3
-- title:
--   BN: one sub transpose mul inv mul
-- statement:
--   **SC08.** Woodbury companion identity:
--   `I - Fᵀ (L + F Fᵀ)⁻¹ F = (I + Fᵀ L⁻¹ F)⁻¹`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L55-L85
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L55-L85

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.one_sub_transpose_mul_inv_mul (L : Matrix ι ι R) (F : Matrix ι κ R)
    (hL : IsUnit L) (hW : IsUnit (1 + Fᵀ * L⁻¹ * F)) :
    (1 : Matrix κ κ R) - Fᵀ * (L + F * Fᵀ)⁻¹ * F = (1 + Fᵀ * L⁻¹ * F)⁻¹ := by sorry
