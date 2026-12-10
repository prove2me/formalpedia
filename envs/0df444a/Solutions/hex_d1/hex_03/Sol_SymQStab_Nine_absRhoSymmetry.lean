-- Prove2me | solution 1 for SymQStab.Nine.absRhoSymmetry
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:18:10.726092+00:00
-- url     : https://prove2.me/submissions/432d7211-c2d8-4073-9634-19b2b361d06b

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6a.hex_94.Thm_SymQStab_Expect_cubeNegate

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      expect (fun x => Sq 9 (noiseOp ρ f x)) = expect (fun x => Sq 9 (noiseOp |ρ| f x)) := by
  intro N f ρ
  have hkern : ∀ (r : ℝ) (a b : Bool),
      (if a = b then (1 + -r) / 2 else (1 - -r) / 2) =
        (if Bool.not a = b then (1 + r) / 2 else (1 - r) / 2) := by
    intro r a b
    cases a <;> cases b <;> simp <;> ring
  have hker : ∀ (r : ℝ) (x y : Fin N → Bool),
      noiseKernel (-r) x y = noiseKernel r (fun i => Bool.not (x i)) y := by
    intro r x y
    unfold noiseKernel
    apply Finset.prod_congr rfl
    intro i _
    have hh := hkern r (x i) (y i)
    simpa using hh
  have hneg : ∀ (r : ℝ) (x : Fin N → Bool),
      noiseOp (-r) f x = noiseOp r f (fun i => Bool.not (x i)) := by
    intro r x
    unfold noiseOp
    apply Finset.sum_congr rfl
    intro y _
    rw [hker r x y]
  rcases le_or_gt 0 ρ with hρ | hρ
  · rw [abs_of_nonneg hρ]
  · rw [abs_of_neg hρ]
    have hpt : (fun x => Sq 9 (noiseOp (-ρ) f x)) =
        (fun x => Sq 9 (noiseOp ρ f (fun i => Bool.not (x i)))) := by
      funext x
      rw [hneg ρ x]
    rw [hpt]
    exact (SymQStab.Expect.cubeNegate N (fun x => Sq 9 (noiseOp ρ f x))).symm
