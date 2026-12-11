-- Prove2me | Theorems.hex_16.hex_24.Thm_SymQStab_Nine_reflectDictator
-- name    : SymQStab.Nine.reflectDictator
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:46:22.415866+00:00
-- url     : https://prove2.me/theorems/16240a3d-59cf-5cef-a3ea-a4ca99109ad1
-- title:
--   Dictatorship is preserved under coordinate reflections
-- statement:
--   ## Dictatorship is preserved under coordinate reflections
--
--   **Mechanism lemma.** Let $m : \{-1,1\}^n \to \{-1,1\}$ be a mask and let $g(x) = f(x \mathbin{\mathrm{xor}} m)$. If $g$ is a dictator, then so is $f$.
--
--   This is what makes the equality case of the monotone rearrangement informative: if the rearrangement of $f$ is a dictator and the rearrangement only differs from $f$ by a reflection, then $f$ itself is a dictator, and the strict $q = 9$ inequality for non-dictators follows.
--
--   The upstream donor is `YuQ9.Reduction.SortHull.isDictator_of_comp_reflectMask` (`YuQ9/Reduction/SortHull.lean:321`), with the reflection $x \mapsto x \mathbin{\mathrm{xor}} m$ defined in `QStab.Basic.Defs.reflectMask` (`QStab/Basic/Defs.lean:85`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.reflectDictator :
    (∀ (N : ℕ) (f g : (Fin N → Bool) → ℝ) (m : Fin N → Bool),
      (∀ x, g x = f (fun y => Bool.xor (x y) (m y))) →
      IsDictator g → IsDictator f) := by
  sorry
