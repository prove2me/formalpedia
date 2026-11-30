-- Prove2me | Theorems.hex_43.hex_5b.Thm_Matrix_self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
-- name    : Matrix.self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:53.586498+00:00
-- url     : https://prove2.me/theorems/435b872d-05f7-5987-9f31-6e6324fd7753
-- title:
--   Matrix: self adjoint apply eq sum sq singular Value left Rank One
-- statement:
--   Operator-action form of the left Gram decomposition:
--   `A A† y = Σ i, s_i^2 (u_i ⊗ u_i*) y`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L506-L547
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L506-L547

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
    (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) y =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.leftSingularVector i)) y := by sorry
