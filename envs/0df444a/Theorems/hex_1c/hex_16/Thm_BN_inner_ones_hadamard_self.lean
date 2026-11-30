-- Prove2me | Theorems.hex_1c.hex_16.Thm_BN_inner_ones_hadamard_self
-- name    : BN.inner_ones_hadamard_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:41:52.498758+00:00
-- url     : https://prove2.me/theorems/1c161e7f-dbef-50cb-a6ac-20505524e72e
-- title:
--   BN: inner ones hadamard self
-- statement:
--   The BN construction uses the inner ones hadamard self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L182-L185
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L182-L185

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [DecidableEq n] [LinearOrder n]

theorem BN.inner_ones_hadamard_self (X : Matrix n n ℝ) :
    inner (ones : Matrix n n ℝ) (X ⊙ X) = inner X X := by sorry
