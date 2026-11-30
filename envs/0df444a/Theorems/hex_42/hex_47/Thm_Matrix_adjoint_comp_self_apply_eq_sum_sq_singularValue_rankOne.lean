-- Prove2me | Theorems.hex_42.hex_47.Thm_Matrix_adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
-- name    : Matrix.adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:48.872243+00:00
-- url     : https://prove2.me/theorems/4247946d-a3d4-5e27-a06b-fca36671d943
-- title:
--   Matrix: adjoint comp self apply eq sum sq singular Value rank One
-- statement:
--   Operator-action form of the right Gram decomposition:
--   `A† A x = Σ i, s_i^2 (v_i ⊗ v_i*) x`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L436-L471
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L436-L471

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.adjoint_comp_self_apply_eq_sum_sq_singularValue_rankOne
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) x =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.rightSingularVectorBasis i) (A.rightSingularVectorBasis i)) x := by sorry
