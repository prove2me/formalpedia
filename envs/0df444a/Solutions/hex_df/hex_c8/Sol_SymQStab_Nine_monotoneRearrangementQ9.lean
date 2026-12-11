-- Prove2me | solution 1 for SymQStab.Nine.monotoneRearrangementQ9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:11:51.846877+00:00
-- url     : https://prove2.me/submissions/f27ebe7b-0983-487e-a499-8720b846d2ee

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_e0.hex_32.Thm_SymQStab_Nine_compression

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → 0 < ρ → ρ < 1 →
        ∃ g' : (Fin N → Bool) → ℝ,
          IsBalanced g' ∧ IsBoolean g' ∧ IsMonotone g' ∧
          expect (fun x => F9 (noiseOp ρ g x)) ≤ expect (fun x => F9 (noiseOp ρ g' x)) := by
  intro N g ρ hbal hbool h0 h1
  obtain ⟨g', hg'1, hg'2, hg'3, hg'4, _⟩ :=
    SymQStab.Nine.compression N g ρ hbal hbool h0.le h1.le
  exact ⟨g', hg'1, hg'2, hg'3, hg'4⟩
