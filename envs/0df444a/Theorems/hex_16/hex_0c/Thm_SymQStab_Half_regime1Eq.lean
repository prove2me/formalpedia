-- Prove2me | Theorems.hex_16.hex_0c.Thm_SymQStab_Half_regime1Eq
-- name    : SymQStab.Half.regime1Eq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:55.505222+00:00
-- url     : https://prove2.me/theorems/160cb2e5-0b50-5147-9661-33486535ae50
-- title:
--   Regime I: equality only for dictators on 0 < |rho| <= 1/4
-- statement:
--   ## Regime I: equality cases (Section 4.2)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $0 < |\rho| \le 1/4$, the equality $\Delta_\rho(f) = 0$ holds **if and only if** $f$ is a dictator or an anti-dictator.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.regime1Eq :
    HalfOrderQuarterEquality := by
  sorry
