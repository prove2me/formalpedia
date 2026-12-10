-- Prove2me | Theorems.hex_34.hex_2f.Thm_SymQStab_Nine_f9Even
-- name    : SymQStab.Nine.f9Even
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:02.712098+00:00
-- url     : https://prove2.me/theorems/342fe917-9a72-5e43-9c04-056646014905
-- title:
--   The polynomial potential F9 is even
-- statement:
--   ## The polynomial potential $F_9$ is even
--
--   **Toolkit lemma.** $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8$ is a polynomial in $t^2$, so $F_9(-t) = F_9(t)$.
--
--   Evenness is what makes the $q = 9$ statement a statement about $|\rho|$ rather than about $\rho$, and it is the hypothesis of the master combinator of the manuscript (the even-potential version of the convex-hull lift). The upstream donor is `YuQ9.SpecSanity.F9_neg` (`YuQ9/SpecSanity.lean:74`); here it is stated as a platform card because the specification module carries the evenness only in prose.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.f9Even :
    (∀ t : ℝ, F9 (-t) = F9 t) := by
  sorry
