-- Prove2me | Theorems.hex_22.hex_99.Thm_BN_posSemidef_diagonal_mul_mul_diagonal
-- name    : BN.posSemidef_diagonal_mul_mul_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:30.61488+00:00
-- url     : https://prove2.me/theorems/22993618-a593-50d6-89e4-56fe49d820b2
-- title:
--   BN: pos Semidef diagonal mul mul diagonal
-- statement:
--   A real diagonal congruence preserves positive semidefiniteness.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L204-L208
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L204-L208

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

theorem BN.posSemidef_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) (v : n → ℝ) :
    (diagonal v * Y * diagonal v).PosSemidef := by sorry
