-- Prove2me | solution 1 for Kyprianou.Ch06.atomlessWalkNoTies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:04:17.033122+00:00
-- url     : https://prove2.me/submissions/6c71f00f-df91-44a7-8452-906efd405d7d

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- An atomless common increment law makes all distinct random walk
epochs have distinct positions, almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hAtom : ∀ x : Real, P {w | S 1 w = x} = 0) :
    ∀ᵐ w ∂P, Function.Injective (fun n => S n w) := by
  let mu := P.map (S 1)
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  have hm (x : Real) : mu {x} = 0 := by
    rw [Measure.map_apply (hS 1) (measurableSet_singleton x)]
    exact hAtom x
  have hsum (l : Nat) : (Measure.pi (fun _ : Fin (l+1) => mu))
      {v | ∑ i, v i = (0:Real)} = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => Real) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (l+1) => mu) 0
    let B : Set (Real × (Fin l → Real)) := {z | z.1 + ∑ i, z.2 i = 0}
    have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) measurable_const
    have hpre : e ⁻¹' B = {v | ∑ i, v i = (0:Real)} := by
      ext v
      change (v 0 + ∑ i : Fin l, v ((0 : Fin (l+1)).succAbove i) = 0) ↔ _
      rw [← Fin.sum_univ_succAbove]
      rfl
    rw [← hpre, ← Measure.map_apply e.measurable hB, he.map_eq]
    rw [Measure.prod_apply_symm hB]
    have hz (v : Fin l → Real) : mu ((fun x : Real => (x,v)) ⁻¹' B) = 0 := by
      have hset : (fun x : Real => (x,v)) ⁻¹' B = {-∑ i, v i} := by
        ext x
        simp [B, add_eq_zero_iff_eq_neg]
      rw [hset, hm]
    simp_rw [hz, lintegral_zero]
  have hlt (a b : Nat) (hab : a < b) : P {w | S a w = S b w} = 0 := by
    let l := b-a-1
    have hb : a+(l+1)=b := by dsimp [l]; omega
    let I (n : Nat) (w : Omega) := S (n+1) w - S n w
    let V : Set (Fin (l+1) → Real) := {v | ∑ i, v i = (0:Real)}
    have hV : MeasurableSet V := measurableSet_eq_fun (by fun_prop) measurable_const
    have hI (i : Nat) : Measurable (I i) := (hS _).sub (hS _)
    have hr (A : Fin (a+(l+1)) → Set Real) (hA : ∀ i, MeasurableSet (A i)) :
        P (univ ∩ {w | ∀ i : Fin (a+(l+1)), I i.val w ∈ A i}) =
          P univ * ∏ i, mu (A i) := by
      simp only [univ_inter, measure_univ, one_mul, mu, Measure.map_apply (hS 1) (hA _)]
      exact hRect _ A hA
    have h := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ a (l+1)
      hr univ V MeasurableSet.univ hV
    simp only [univ_inter, mem_univ, true_and, measure_univ, one_mul] at h
    have hset : {w | (fun j : Fin (l+1) => I (a+j.val) w) ∈ V} = {w | S a w = S b w} := by
      ext w
      change (∑ j : Fin (l+1), I (a+j.val) w) = 0 ↔ S a w = S b w
      rw [Fin.sum_univ_eq_sum_range (fun j : Nat => I (a+j) w)]
      have ht : (∑ j ∈ Finset.range (l+1), I (a+j) w) = S b w-S a w := by
        rw [← hb]
        exact Finset.sum_range_sub (fun j => S (a+j) w) (l+1)
      rw [ht, sub_eq_zero, eq_comm]
    rw [← hset, h, hsum]
  have ha (a b : Nat) : ∀ᵐ w ∂P, S a w = S b w → a=b := by
    by_cases h : a=b
    · simp [h]
    · have hz : P {w | S a w = S b w} = 0 := by
        rcases lt_or_gt_of_ne h with hab|hba
        · exact hlt a b hab
        · simpa only [eq_comm] using hlt b a hba
      filter_upwards [ae_iff.mpr (by simpa using hz :
        P {w | ¬ S a w ≠ S b w} = 0)] with w hw
      exact fun he => (hw he).elim
  change ∀ᵐ w ∂P, ∀ a b : Nat, S a w = S b w → a=b
  exact ae_all_iff.mpr fun a => ae_all_iff.mpr (ha a)
