-- Prove2me | Theorems.hex_38.hex_df.Thm_SymQStab_Nine_sqStrictConvex
-- name    : SymQStab.Nine.sqStrictConvex
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:30:41.734857+00:00
-- url     : https://prove2.me/theorems/38dfe579-2bf6-55e7-9e7d-2a8ba3b51a78
-- title:
--   Strict convexity of the symmetric q-stability potential on [-1,1] for every q > 1
-- statement:
--   ## Strict convexity of the symmetric potential on $[-1,1]$
--
--   For every real exponent $q > 1$, the map $t \mapsto S_q(t) = ((1+t)/2)^q + ((1-t)/2)^q$ is **strictly** convex on $[-1,1]$. Strict convexity is what turns the convex-hull lift into the strict form of the $q$-stability inequality (non-dictators separate strictly from the dictators) and into the dictator-only equality characterisation. The upstream donor is the strict-convexity lemma of `YuQ9.SpecSanity`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.sqStrictConvex :
    ∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  sorry
