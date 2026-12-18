-- Prove2me | Theorems.hex_00.hex_d6.Thm_SymQStab_Half_fullBoundedEq
-- name    : SymQStab.Half.fullBoundedEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:26:22.397465+00:00
-- url     : https://prove2.me/theorems/00d6eb7a-3c4e-5274-ad19-08829e54e939
-- title:
--   Theorem 1.2: equality holds only for dictators and anti-dictators
-- statement:
--   ## The theorem (manuscript Theorem 1.2, equality cases)
--
--   Under the hypotheses of the symmetric $1/2$-stability inequality, for every interior correlation $0 < |\rho| < 1$ the equality
--
--   $\mathbb{E}\!\left[\sqrt{T_\rho g} + \sqrt{1 - T_\rho g}\right] = \sqrt{\frac{1-\rho}{2}} + \sqrt{\frac{1+\rho}{2}}$
--
--   holds **if and only if** $g$ is a dictator or an anti-dictator. The uniqueness is strict: no other balanced function, and in particular no non-Boolean balanced bounded function, attains the bound.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.fullBoundedEq :
    HalfFullBoundedEq := by
  sorry
