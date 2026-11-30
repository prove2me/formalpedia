-- Prove2me | Theorems.hex_1b.hex_f5.Thm_BN_inner_comm
-- name    : BN.inner_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:20.375588+00:00
-- url     : https://prove2.me/theorems/1bf5cf4e-d9a0-5a2e-bf38-86d3535c8c79
-- title:
--   BN: inner comm
-- statement:
--   The Frobenius pairing is symmetric.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L40-L41
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L40-L41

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
variable [Fintype n]

theorem BN.inner_comm (B C : Matrix n n ℝ) : inner B C = inner C B := by sorry
