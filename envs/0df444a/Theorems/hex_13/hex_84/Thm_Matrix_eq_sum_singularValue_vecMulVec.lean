-- Prove2me | Theorems.hex_13.hex_84.Thm_Matrix_eq_sum_singularValue_vecMulVec
-- name    : Matrix.eq_sum_singularValue_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:45.285754+00:00
-- url     : https://prove2.me/theorems/13845ca0-f877-57c0-9eac-872691ae99bf
-- title:
--   Matrix: eq sum singular Value vec Mul Vec
-- statement:
--   Literal matrix form of the SVD reconstruction:
--   `A = Σ i, s_i • vecMulVec u_i (star v_i)`, i.e. `A = Σ i s_i u_i v_iᴴ`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L375-L387
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L375-L387

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.eq_sum_singularValue_vecMulVec (A : Matrix m n 𝕜) :
    A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.rightSingularVectorBasis i)) := by sorry
