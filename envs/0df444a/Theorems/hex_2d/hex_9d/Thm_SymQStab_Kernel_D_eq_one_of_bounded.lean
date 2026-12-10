-- Prove2me | Theorems.hex_2d.hex_9d.Thm_SymQStab_Kernel_D_eq_one_of_bounded
-- name    : SymQStab.Kernel.D_eq_one_of_bounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:32:23.558278+00:00
-- url     : https://prove2.me/theorems/2d9d41e7-a353-58bd-91b0-7a05b97ee4fa
-- title:
--   On the unit interval, D equals 1 exactly at |t| = 1
-- statement:
--   ## Equality in the half-order functional on the unit interval
--
--   Restricted to the unit interval, D(t) = 1 holds if and only if |t| = 1.
--
--   This is the form used in the endpoint regime |rho| = 1, where the boundedness hypothesis |f x| <= 1 is available and turns the global statement D t = 1 iff 1 <= |t| into the sharp statement D t = 1 iff |t| = 1.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.D_eq_one_of_bounded :
    ∀ t : ℝ, |t| ≤ 1 → (D t = 1 ↔ |t| = 1) := by
  sorry
