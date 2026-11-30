-- Prove2me | Theorems.hex_04.hex_bc.Thm_BN_submatrix_mul_transpose
-- name    : BN.submatrix_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:00:07.075453+00:00
-- url     : https://prove2.me/theorems/04bc2b5d-8629-58b7-bb04-71d07f01b98c
-- title:
--   BN: submatrix mul transpose
-- statement:
--   The BN construction uses the submatrix mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L227-L232
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L227-L232

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
variable {ι κ : Type*}

theorem BN.submatrix_mul_transpose {r : ℕ}
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    (X * Yᵀ).submatrix I J = X.submatrix I id * (Y.submatrix J id)ᵀ := by sorry
