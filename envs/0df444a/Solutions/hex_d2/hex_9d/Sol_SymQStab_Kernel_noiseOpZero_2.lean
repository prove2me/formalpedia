-- Prove2me | solution 2 for SymQStab.Kernel.noiseOpZero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T03:27:32.847406+00:00
-- url     : https://prove2.me/submissions/96e2bb01-a1e1-463a-ad9c-f3b2a01d0d26

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool),
    noiseOp (N := N) 0 f x = (1 / 2 : ℝ) ^ N * ∑ y, f y := by
  intro N f x
  unfold noiseOp
  have hk : ∀ y : Fin N → Bool, noiseKernel (N := N) 0 x y = (1 / 2 : ℝ) ^ N := by
    intro y
    unfold noiseKernel
    have hstep : ∀ i : Fin N,
        (if x i = y i then (1 + 0) / 2 else (1 - 0) / 2) = (1 / 2 : ℝ) := by
      intro i
      split_ifs <;> norm_num
    have hprod : (∏ i : Fin N, if x i = y i then (1 + 0) / 2 else (1 - 0) / 2)
        = ∏ i : Fin N, (1 / 2 : ℝ) := by
      refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
      intro i _
      exact hstep i
    rw [hprod]
    simp [Finset.prod_const]
  simp_rw [hk]
  rw [← Finset.mul_sum]

#print axioms solution
