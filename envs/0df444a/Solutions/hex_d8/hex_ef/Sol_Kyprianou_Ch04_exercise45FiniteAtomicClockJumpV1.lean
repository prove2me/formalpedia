-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteAtomicClockJumpV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:28:44.139873+00:00
-- url     : https://prove2.me/submissions/7fc94b58-323c-45f3-89af-a9b0cdea16e1

import Mathlib
import Theorems.hex_dd.hex_d2.Thm_Kyprianou_Ch04_exercise45FiniteStepJumpV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Exact jump of a finite atomic cumulative mark integral. -/
theorem solution (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (b : ℝ) (t : NNReal) (ht : 0 < t) :
    let f : NNReal → ℝ := fun s => b * (s : ℝ) +
      ∫ p in {p : ℝ × ℝ | p.1 ≤ (s : ℝ)}, p.2 ∂μ
    ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) ∧
      f t - l = ∫ p in {(t : ℝ)} ×ˢ (univ : Set ℝ), p.2 ∂μ := by
  intro f
  let a : ℝ × ℝ → ℝ := fun p => (μ {p}).toReal * p.2
  have hsum (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      (∫ p in B, p.2 ∂μ) = ∑ p ∈ S, if p ∈ B then a p else 0 := by
    rw [← integral_indicator hB]
    conv_lhs => rw [hS]
    rw [integral_finsetSum_measure fun p _ =>
      (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)]
    apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    by_cases hp : p ∈ B <;> simp [Set.indicator_apply,hp,a]
  have hEq (s : NNReal) :
      f s = b * (s : ℝ) + ∑ p ∈ S, if p.1 ≤ (s : ℝ) then a p else 0 := by
    dsimp only [f]
    rw [hsum _ (measurableSet_le measurable_fst measurable_const)]
    rfl
  obtain ⟨l,hl,hj⟩ := Kyprianou.Ch04.exercise45FiniteStepJumpV1 S Prod.fst a b t ht
  refine ⟨l,hl.congr (fun s => (hEq s).symm),?_⟩
  rw [hEq t, hj, hsum _ ((measurableSet_singleton _).prod MeasurableSet.univ)]
  apply Finset.sum_congr rfl
  intro p _
  simp
