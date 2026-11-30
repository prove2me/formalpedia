-- Prove2me | Theorems.hex_39.hex_ea.Thm_Matrix_mul_conjTranspose_eq_sum_sq_singularValue_vecMulVec
-- name    : Matrix.mul_conjTranspose_eq_sum_sq_singularValue_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:18.558398+00:00
-- url     : https://prove2.me/theorems/39ea1997-d381-579a-b523-43312120367a
-- title:
--   Matrix: mul conj Transpose eq sum sq singular Value vec Mul Vec
-- statement:
--   Literal matrix form of HDP Remark 4.1.4 for the left Gram matrix:
--   `A * Aᴴ = Σ i, s_i^2 • vecMulVec u_i (star u_i)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L553-L567
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L553-L567

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.mul_conjTranspose_eq_sum_sq_singularValue_vecMulVec [DecidableEq m]
    (A : Matrix m n 𝕜) :
    A * Aᴴ =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.leftSingularVector i)) := by sorry
