-- Prove2me | Theorems.hex_41.hex_cb.Thm_BN_schur_prod_expand
-- name    : BN.schur_prod_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:15.548138+00:00
-- url     : https://prove2.me/theorems/41cb3975-46c4-44e2-98b3-a1199946c228
-- title:
--   BN: schur prod expand
-- statement:
--   The BN construction uses the schur prod expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1830-L1846
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1830-L1846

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
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.schur_prod_expand {ε τ κ : Type*} [Fintype ε] [Fintype τ] [Fintype κ]
    [DecidableEq ε]
    (Z : Matrix τ ε ℝ) (EE : Matrix ε ε ℝ) (U : Matrix τ κ ℝ)
    (FE : Matrix ε κ ℝ) (Z' : Matrix ε τ ℝ)
    (hL : EE⁻¹ * EE = 1) (hR : EE * EE⁻¹ = 1) :
    (Z * EE + U * FEᵀ) * EE⁻¹ * (EE * Z' + FE * Uᵀ) =
      Z * EE * Z' + Z * FE * Uᵀ + U * FEᵀ * Z' +
        U * FEᵀ * EE⁻¹ * FE * Uᵀ := by sorry
