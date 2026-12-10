-- Prove2me | Theorems.hex_39.hex_f0.Thm_SymQStab_Nine_sqConvex
-- name    : SymQStab.Nine.sqConvex
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:30:42.048722+00:00
-- url     : https://prove2.me/theorems/39f09d57-fd77-5089-a5fb-087236fac259
-- title:
--   Convexity of the symmetric q-stability potential on [-1,1] for every q >= 1
-- statement:
--   ## Convexity of the symmetric potential on $[-1,1]$
--
--   For every real exponent $q \ge 1$, the map $t \mapsto S_q(t) = ((1+t)/2)^q + ((1-t)/2)^q$ is convex on $[-1,1]$. This is the analytic fact that lets the convex-hull lifting mechanism of Section 4.1 transport the symmetric $q$-stability inequality from Boolean inputs to bounded inputs, for the whole family of exponents. The upstream donor is the strict-convexity lemma of `YuQ9.SpecSanity` (`Sq q` is strictly convex on $[-1,1]$ for $q > 1$).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.sqConvex :
    ∀ (q : ℝ), 1 ≤ q → ConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  sorry
