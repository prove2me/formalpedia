-- Prove2me | Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
-- name    : BN.inner_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:52.104253+00:00
-- url     : https://prove2.me/theorems/153d32b9-237a-56a8-a59a-6154540516b1
-- title:
--   BN: inner eq sum
-- statement:
--   Expanding the Frobenius pairing as an entrywise sum. This identity does not
--   require symmetry of either argument; in particular it yields the
--   Frobenius–Hadamard formula for a symmetric first factor.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L66-L69
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L66-L69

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

theorem BN.inner_eq_sum (B C : Matrix n n ℝ) :
    inner B C = ∑ i, ∑ j, B i j * C i j := by sorry
