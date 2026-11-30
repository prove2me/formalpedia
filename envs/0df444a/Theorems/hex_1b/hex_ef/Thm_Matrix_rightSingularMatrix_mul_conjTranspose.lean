-- Prove2me | Theorems.hex_1b.hex_ef.Thm_Matrix_rightSingularMatrix_mul_conjTranspose
-- name    : Matrix.rightSingularMatrix_mul_conjTranspose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:03.593249+00:00
-- url     : https://prove2.me/theorems/1befd9ca-2f44-5904-aec3-3be536be3d1c
-- title:
--   Matrix: right Singular Matrix mul conj Transpose
-- statement:
--   The right-singular-vector matrix is unitary after identifying its two finite index types.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L410-L412
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L410-L412

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.rightSingularMatrix_mul_conjTranspose (A : Matrix m n 𝕜) :
    A.rightSingularMatrix * A.rightSingularMatrixᴴ = 1 := by sorry
