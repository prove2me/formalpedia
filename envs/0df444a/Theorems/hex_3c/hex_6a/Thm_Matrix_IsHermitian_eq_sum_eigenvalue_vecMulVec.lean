-- Prove2me | Theorems.hex_3c.hex_6a.Thm_Matrix_IsHermitian_eq_sum_eigenvalue_vecMulVec
-- name    : Matrix.IsHermitian.eq_sum_eigenvalue_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:31.862375+00:00
-- url     : https://prove2.me/theorems/3c6ae798-6ecc-5957-bd1a-4ff79c148eb9
-- title:
--   Is Hermitian: eq sum eigenvalue vec Mul Vec
-- statement:
--   Literal rank-one spectral decomposition of a Hermitian matrix:
--   `A = Σ i, λ_i • vecMulVec u_i (star u_i)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L635-L683
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L635-L683

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

theorem Matrix.IsHermitian.eq_sum_eigenvalue_vecMulVec :
    A =
      ∑ i : Fin (Fintype.card n),
        (hA.eigenvaluesToEuclideanLin i : 𝕜) •
          Matrix.vecMulVec (hA.eigenvectorBasisToEuclideanLin i)
            (star (hA.eigenvectorBasisToEuclideanLin i)) := by sorry
