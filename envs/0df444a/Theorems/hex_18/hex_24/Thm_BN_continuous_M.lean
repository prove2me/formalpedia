-- Prove2me | Theorems.hex_18.hex_24.Thm_BN_continuous_M
-- name    : BN.continuous_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:31.892164+00:00
-- url     : https://prove2.me/theorems/18240985-5d6a-5053-a7b8-a8d9d9192344
-- title:
--   BN: continuous M
-- statement:
--   The BN construction uses the continuous M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L230-L236
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L230-L236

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

theorem BN.continuous_M : Continuous (fun X : Matrix n n ℝ => M X) := by sorry
