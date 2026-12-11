-- Prove2me | Theorems.hex_44.hex_98.Thm_SymQStab_Nine_intervalBoundedLiftStrictEq
-- name    : SymQStab.Nine.intervalBoundedLiftStrictEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T07:50:36.02907+00:00
-- url     : https://prove2.me/theorems/44987810-9452-56d0-85ea-6671ab36685d
-- title:
--   The strict convex-hull lift of the q = 9 inequality to bounded functions, with the dictator-only equality case (corrected statement)
-- statement:
--   ## The strict convex-hull lift of the symmetric q-stability inequality, with the dictator-only equality case
--
--   For every $q > 1$ at which the symmetric potential $Sq q$ is strictly convex on $[-1, 1]$, if the strict symmetric $q$-stability inequality holds for every balanced **Boolean non-dictator** at every interior correlation, then it holds for every balanced **bounded non-dictator**, and a balanced bounded function attains equality exactly when it is a dictator.
--
--   *Why this card exists.* The earlier card @@SymQStab.Nine.intervalBoundedLiftStrict@@ has been **disproved** on the platform: its strict conjunct quantified over all balanced bounded functions without the hypothesis that the function is not a dictator, and so contradicted its own equality conjunct, which says that a dictator attains equality. This card is the corrected statement - the strict conjunct now carries the hypothesis $\neg IsDictator f$, and the equality conjunct is unchanged.
--
--   *Why the statement is true.* A bounded balanced function with at least two fractional vertices splits into a convex combination of two bounded balanced functions with fewer fractional vertices; the noise operator is linear, so strict convexity of $Sq q$ makes the value of the combination strictly smaller than the corresponding combination of the values, and an induction on the number of fractional vertices carries the strict inequality up. Equality is therefore possible only in the Boolean case, and there only for a dictator. The upstream donor is @@YuQ9.Reduction.SortHull.even_strictConvex_bounded_and_eq@@ (@@YuQ9/Reduction/SortHull.lean:296@@).
--
--   *Formalization Note.* The children of this card are the splitting lemma @@SymQStab.Hull.split@@ and the sharp value of a dictator @@SymQStab.Nine.dictatorValue@@, both already proved on the platform.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalBoundedLiftStrictEq :
    ∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) →
    ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) ∧
     (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f))) := by
  sorry
