-- Prove2me | solution 1 for SymQStab.Nine.booleanStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T04:47:39.19976+00:00
-- url     : https://prove2.me/submissions/36e7e654-a803-4876-a7f4-becdef545f1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_e0.hex_32.Thm_SymQStab_Nine_compression
import Theorems.hex_13.hex_0d.Thm_SymQStab_Nine_dictatorValue
import Theorems.hex_ea.hex_3a.Thm_SymQStab_Nine_monotoneStrict
import Theorems.hex_16.hex_24.Thm_SymQStab_Nine_reflectDictator

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  intro N f ρ hbal hbool hdict h0 h1
  obtain ⟨g, hgbal, hgbool, hgmono, hle, heq⟩ :=
    SymQStab.Nine.compression N f ρ hbal hbool h0.le h1.le
  by_cases hgd : IsDictator g
  · have hgv : expect (fun x => F9 (noiseOp ρ g x)) = F9 |ρ| :=
      SymQStab.Nine.dictatorValue N g ρ hgd
    have hρabs : |ρ| = ρ := abs_of_pos h0
    have hle' : expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 ρ := by
      calc expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) := hle
           _ = F9 |ρ| := hgv
           _ = F9 ρ := by rw [hρabs]
    refine lt_of_le_of_ne hle' ?_
    intro heqf
    have hgm : expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) := by
      calc expect (fun x => F9 (noiseOp ρ f x)) = F9 ρ := heqf
           _ = F9 |ρ| := by rw [hρabs]
           _ = expect (fun x => F9 (noiseOp ρ g x)) := hgv.symm
    obtain ⟨m, hm⟩ := heq h0 h1 hgm
    exact hdict (SymQStab.Nine.reflectDictator N f g m hm hgd)
  · have hmono := SymQStab.Nine.monotoneStrict N g ρ hgbal hgbool hgmono hgd h0 h1
    exact lt_of_le_of_lt hle hmono
