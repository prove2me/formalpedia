-- Prove2me | Theorems.hex_1e.hex_9c.Thm_SymQStab_Nine_q9BoundedEq
-- name    : SymQStab.Nine.q9BoundedEq
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:26:23.896523+00:00
-- url     : https://prove2.me/theorems/1e9ce5c7-da46-5595-90f0-dd2118965299
-- title:
--   Theorem 1.3: equality at q = 9 holds only for dictators and anti-dictators
-- statement:
--   ## The theorem (manuscript Theorem 1.3, equality cases)
--
--   Under the hypotheses of the symmetric $9$-stability inequality, for every interior correlation $0 < |\rho| < 1$ equality holds **if and only if** $g$ is a dictator or an anti-dictator. In particular, every balanced Boolean function that is neither a dictator nor an anti-dictator satisfies the inequality strictly, as does every non-Boolean balanced bounded function.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.q9BoundedEq :
    Q9AtNineBoundedEq := by
  sorry
