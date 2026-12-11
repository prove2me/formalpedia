-- Prove2me | Theorems.hex_0c.hex_a7.Thm_SymQStab_Nine_convexEvenLift
-- name    : SymQStab.Nine.convexEvenLift
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:28:09.458046+00:00
-- url     : https://prove2.me/theorems/0ca7c096-f28b-5651-b9b5-4b0b5fde2dfa
-- title:
--   The convex-hull lift of the q = 9 inequality to bounded functions, with the dictator-only equality case
-- statement:
--   ## The convex-hull lift of the $q = 9$ inequality, with its equality cases
--
--   **Mechanism lemma** (the formalisation of the convex-hull lifting step of Section 4.1). Assume the strict $q = 9$ inequality for balanced Boolean non-dictators on $0 < \rho < 1$. Then:
--
--   1. the weak $q = 9$ inequality holds for every balanced **bounded** function on $|\rho| ≤ 1$;
--   2. for $0 < |\rho| < 1$, equality for a balanced bounded function holds **if and only if** the function is a dictator or an anti-dictator.
--
--   The mechanism is the classical one: every balanced bounded function is a convex combination of balanced Boolean functions, and $F_9$ is even and strictly convex on $[-1,1]$. The upstream donor is `YuQ9.Reduction.SortHull.even_strictConvex_bounded_and_eq`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.convexEvenLift :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ) →
    ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) ∧
     (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f))) := by
  sorry
