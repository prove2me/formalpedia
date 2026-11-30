-- Prove2me | solution 1 for BN.det_mul_eq_zero_of_three_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:58.224874+00:00
-- url     : https://prove2.me/submissions/6819ccae-dd02-494e-85d1-9d74d1c5f2f1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Theorems.hex_b2.hex_08.Thm_BN_det_eq_zero_of_rank_lt

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {r : ℕ} (hr : 3 < r)
    (P : Matrix (Fin r) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin r) ℝ) :
    (P * Q).det = 0 := by
  refine det_eq_zero_of_rank_lt ?_
  have hle : (P * Q).rank ≤ 3 :=
    (rank_mul_le_left P Q).trans P.rank_le_width
  omega
end BN
