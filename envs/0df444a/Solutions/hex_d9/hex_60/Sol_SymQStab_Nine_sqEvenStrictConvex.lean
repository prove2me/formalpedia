-- Prove2me | solution 1 for SymQStab.Nine.sqEvenStrictConvex
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T05:45:51.912659+00:00
-- url     : https://prove2.me/submissions/2978bb49-bff8-4513-a5d4-3a8d2942e343

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_77.hex_fc.Thm_SymQStab_Nine_sqEven
import Theorems.hex_38.hex_df.Thm_SymQStab_Nine_sqStrictConvex

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    (∀ q : ℝ, ∀ t : ℝ, Sq q (-t) = Sq q t) ∧
    (∀ q : ℝ, 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q)) := by
  constructor
  · intro q t
    exact SymQStab.Nine.sqEven q t
  · intro q hq
    exact SymQStab.Nine.sqStrictConvex q hq
