-- Prove2me | Theorems.hex_06.hex_db.Thm_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector
-- name    : Matrix.apply_rightSingularVectorBasis_eq_smul_leftSingularVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:29.572794+00:00
-- url     : https://prove2.me/theorems/06dbcded-0540-5ae7-b840-e92e8cd9665e
-- title:
--   Matrix: apply right Singular Vector Basis eq smul left Singular Vector
-- statement:
--   The SVD proof relation `A v_i = s_i u_i` for nonzero singular values.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L196-L205
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L196-L205

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.apply_rightSingularVectorBasis_eq_smul_leftSingularVector
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by sorry
