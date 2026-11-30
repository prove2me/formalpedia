-- Prove2me | Theorems.hex_1a.hex_99.Thm_Matrix_rightSingularMatrix_conjTranspose_mul_self
-- name    : Matrix.rightSingularMatrix_conjTranspose_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:00.915098+00:00
-- url     : https://prove2.me/theorems/1a9976a1-1ae9-5ed2-a10c-7d868227b96d
-- title:
--   Matrix: right Singular Matrix conj Transpose mul self
-- statement:
--   The right-singular-vector matrix has orthonormal columns: `VᴴV = I`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L405-L407
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L405-L407

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.rightSingularMatrix_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    A.rightSingularMatrixᴴ * A.rightSingularMatrix = 1 := by sorry
