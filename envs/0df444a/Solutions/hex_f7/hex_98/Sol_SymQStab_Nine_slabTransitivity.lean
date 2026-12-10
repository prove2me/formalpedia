-- Prove2me | solution 1 for SymQStab.Nine.slabTransitivity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:55:57.714906+00:00
-- url     : https://prove2.me/submissions/8798a3ca-1cb0-48bc-87a3-7e53074d1922

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (rLo rMid rHi : ℝ),
    MonotoneSlabStrict rLo rMid → MonotoneSlabStrict rMid rHi → MonotoneSlabStrict rLo rHi := by
  intro rLo rMid rHi h1 h2 N g ρ hbal hbool hmono hdict hlo hhi
  by_cases hc : ρ ≤ rMid
  · exact h1 N g ρ hbal hbool hmono hdict hlo hc
  · exact h2 N g ρ hbal hbool hmono hdict (le_of_not_ge hc) hhi
