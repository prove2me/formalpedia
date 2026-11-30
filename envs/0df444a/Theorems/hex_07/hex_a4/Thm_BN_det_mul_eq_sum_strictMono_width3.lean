-- Prove2me | Theorems.hex_07.hex_a4.Thm_BN_det_mul_eq_sum_strictMono_width3
-- name    : BN.det_mul_eq_sum_strictMono_width3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:00:59.973137+00:00
-- url     : https://prove2.me/theorems/07a44b44-2235-5fcf-9694-42e7cd311b31
-- title:
--   BN: det mul eq sum strict Mono width3
-- statement:
--   Cauchy–Binet for `P * Q` with middle index `Fin 3`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L197-L223
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L197-L223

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

theorem BN.det_mul_eq_sum_strictMono_width3 {r : ℕ}
    (P : Matrix (Fin r) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin r) ℝ) :
    (P * Q).det =
      ∑ S : StrictMonoFin3 r, (P.submatrix id S.1).det * (Q.submatrix S.1 id).det := by sorry
