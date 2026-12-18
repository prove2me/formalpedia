-- Prove2me | Theorems.hex_09.hex_97.Thm_SymQStab_Half_lowMidBounded
-- name    : SymQStab.Half.lowMidBounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:48.299588+00:00
-- url     : https://prove2.me/theorems/0997b25b-36e1-50ca-909d-0a8de52dbddd
-- title:
--   The moderate-to-high regime |rho| <= R_* for the half-order deficit
-- statement:
--   ## The moderate-to-high regime $|\rho| \le R_*$ (Sections 4.2–4.4)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with
--
--   $$|\rho| \le R_* = \sqrt{1 - \left(\left(\tfrac{11139}{10000}\right)^2 - 1\right)^2} \approx 0.9705814,$$
--
--   the half-order deficit satisfies $\Delta_\rho(f) \ge 0$.
--
--   The radius $R_*$ is the manuscript's $R_*$; in the formalisation it is the constant R_old. The regime is covered by the acyclic chain Regime I, then Regime III, then Regime II, where Regime III supplies the continuation anchor $\rho_0 = 27/50$ used by Regime II's semigroup continuation.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.lowMidBounded :
    HalfOrderOld := by
  sorry
