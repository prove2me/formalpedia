-- Prove2me | Theorems.hex_23.hex_7b.Thm_BN_fromBlocks_add_mul_transpose
-- name    : BN.fromBlocks_add_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:25:13.553411+00:00
-- url     : https://prove2.me/theorems/237b8413-32e8-4f12-a7d8-203e4f317d04
-- title:
--   BN: from Blocks add mul transpose
-- statement:
--   Assembling `FFᵀ + diag(L_EE, L_red)` as a 2×2 block matrix.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L117-L124
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L117-L124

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

theorem BN.fromBlocks_add_mul_transpose {ε τ : Type*}
    [Fintype ε] [DecidableEq ε] [Fintype τ] [DecidableEq τ]
    (LEE : Matrix ε ε R) (Lred : Matrix τ τ R)
    (FE : Matrix ε κ R) (U : Matrix τ κ R) :
    fromRows FE U * (fromRows FE U)ᵀ + fromBlocks LEE 0 0 Lred =
      fromBlocks (LEE + FE * FEᵀ) (FE * Uᵀ) (U * FEᵀ) (Lred + U * Uᵀ) := by sorry
