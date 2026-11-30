-- Prove2me | Theorems.hex_31.hex_43.Thm_BN_vecMulVec_sub_single_mulVec_one
-- name    : BN.vecMulVec_sub_single_mulVec_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:06.704321+00:00
-- url     : https://prove2.me/theorems/314339c6-d036-5451-a783-6658f2909ca9
-- title:
--   BN: vec Mul Vec sub single mul Vec one
-- statement:
--   The BN construction uses the vec Mul Vec sub single mul Vec one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L168-L171
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L168-L171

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
omit [LinearOrder n]

theorem BN.vecMulVec_sub_single_mulVec_one (i j : n) :
    vecMulVec (e i - e j) (e i - e j) *ᵥ (1 : n → ℝ) = 0 := by sorry
