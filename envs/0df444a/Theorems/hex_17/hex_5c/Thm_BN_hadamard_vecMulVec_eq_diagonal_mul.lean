-- Prove2me | Theorems.hex_17.hex_5c.Thm_BN_hadamard_vecMulVec_eq_diagonal_mul
-- name    : BN.hadamard_vecMulVec_eq_diagonal_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:20.943152+00:00
-- url     : https://prove2.me/theorems/175ca070-6320-5140-bbb3-7d583c6c67cb
-- title:
--   BN: hadamard vec Mul Vec eq diagonal mul
-- statement:
--   Hadamard product against a real rank-one matrix is a diagonal congruence.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L191-L196
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L191-L196

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem BN.hadamard_vecMulVec_eq_diagonal_mul [Fintype n] [DecidableEq n]
    (v : n → ℝ) (Y : Matrix n n ℝ) :
    vecMulVec v v ⊙ Y = diagonal v * Y * diagonal v := by sorry
