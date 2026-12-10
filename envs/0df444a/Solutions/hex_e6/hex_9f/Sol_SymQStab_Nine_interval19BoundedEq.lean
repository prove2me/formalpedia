-- Prove2me | solution 1 for SymQStab.Nine.interval19BoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T04:35:54.157103+00:00
-- url     : https://prove2.me/submissions/bd3469b9-dd53-4225-a613-ab7e8ab01d71
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
import Theorems.hex_63.hex_65.Thm_SymQStab_Nine_f9StrictIffSq9
import Theorems.hex_d1.hex_03.Thm_SymQStab_Nine_absRhoSymmetry
import Theorems.hex_2c.hex_01.Thm_SymQStab_Nine_intervalLiftStrict
import Theorems.hex_5e.hex_7a.Thm_SymQStab_Nine_intervalBoundedLiftStrict
import Theorems.hex_38.hex_df.Thm_SymQStab_Nine_sqStrictConvex

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : Q9Interval19BoundedEq := by
  intro N f ρ q hbal hbd hρ0 hρ1 hq1 hq9
  have hBool9 : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 |ρ| := by
    intro N f ρ hbal hbool hdict h0 h1
    by_cases hρ : 0 ≤ ρ
    · have hEq : |ρ| = ρ := abs_of_nonneg hρ
      have h0p : 0 < ρ := by rw [← hEq]; exact h0
      have h1p : ρ < 1 := by rw [← hEq]; exact h1
      have hb := SymQStab.Nine.booleanStrict N f ρ hbal hbool hdict h0p h1p
      have hs := (SymQStab.Nine.f9StrictIffSq9 N f ρ).mp hb
      calc expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ := hs
        _ = Sq 9 |ρ| := by rw [hEq]
    · have hneg : ρ < 0 := lt_of_not_ge hρ
      have hEq : |ρ| = -ρ := abs_of_neg hneg
      have h0p : 0 < -ρ := by rw [← hEq]; exact h0
      have h1p : -ρ < 1 := by rw [← hEq]; exact h1
      have habs := SymQStab.Nine.absRhoSymmetry N f ρ
      have hb := SymQStab.Nine.booleanStrict N f (-ρ) hbal hbool hdict h0p h1p
      have hs := (SymQStab.Nine.f9StrictIffSq9 N f (-ρ)).mp hb
      calc expect (fun x => Sq 9 (noiseOp ρ f x))
          = expect (fun x => Sq 9 (noiseOp |ρ| f x)) := habs
        _ = expect (fun x => Sq 9 (noiseOp (-ρ) f x)) := by rw [hEq]
        _ < Sq 9 (-ρ) := hs
        _ = Sq 9 |ρ| := by rw [hEq]
  have hInt := SymQStab.Nine.intervalLiftStrict hBool9
  have hBoolq : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ| :=
    fun N f ρ hbal hbool hdict h0 h1 => hInt N f ρ q hbal hbool hdict h0 h1 hq1 hq9
  have hres := SymQStab.Nine.intervalBoundedLiftStrict q hq1
    (SymQStab.Nine.sqStrictConvex q hq1) hBoolq
  exact hres.2 N f ρ hbal hbd hρ0 hρ1
