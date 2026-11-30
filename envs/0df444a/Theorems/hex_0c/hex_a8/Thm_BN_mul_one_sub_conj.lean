-- Prove2me | Theorems.hex_0c.hex_a8.Thm_BN_mul_one_sub_conj
-- name    : BN.mul_one_sub_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:23:44.476385+00:00
-- url     : https://prove2.me/theorems/0ca850f3-21f7-5212-9157-8cf293609897
-- title:
--   BN: mul one sub conj
-- statement:
--   Expanding `𝒰 (I - F_Eᵀ (L_EE + F_E F_Eᵀ)⁻¹ F_E) 𝒰ᵀ` as a Schur remainder.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L88-L92
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L88-L92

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

theorem BN.mul_one_sub_conj {ε τ : Type*} [Fintype ε] [DecidableEq ε]
    (U : Matrix τ κ R) (FE : Matrix ε κ R) (A : Matrix ε ε R) :
    U * ((1 : Matrix κ κ R) - FEᵀ * A⁻¹ * FE) * Uᵀ =
      U * Uᵀ - U * FEᵀ * A⁻¹ * FE * Uᵀ := by sorry
