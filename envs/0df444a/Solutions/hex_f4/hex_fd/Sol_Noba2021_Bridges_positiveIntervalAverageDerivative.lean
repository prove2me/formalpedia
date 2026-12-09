-- Prove2me | solution 1 for Noba2021.Bridges.positiveIntervalAverageDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:16:28.080159+00:00
-- url     : https://prove2.me/submissions/4e2eb515-e49d-4faa-a189-8f962890c936

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ε : ℝ) (hf : Continuous f) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    (∀ x, HasDerivAt A ((f (x+2*ε)-f (x+ε))/ε) x) ∧ ContDiff ℝ 1 A := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
  let B (y : ℝ) := ∫ s in 0..y, f s
  have hB (y : ℝ) : HasDerivAt B (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : A = fun x => (B (x+2*ε)-B (x+ε))/ε := by
    funext x
    unfold A B
    rw [intervalIntegral.integral_comp_add_left]
    congr 1
    have h₁ : IntervalIntegrable f volume 0 (x+ε) := hf.intervalIntegrable _ _
    have h₂ : IntervalIntegrable f volume (x+ε) (x+2*ε) := hf.intervalIntegrable _ _
    have H := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    linarith
  have hD (x : ℝ) : HasDerivAt A ((f (x+2*ε)-f (x+ε))/ε) x := by
    have h₁ := (hB (x+2*ε)).comp x ((hasDerivAt_id x).add_const (2*ε))
    have h₂ := (hB (x+ε)).comp x ((hasDerivAt_id x).add_const ε)
    rw [he]
    simpa only [one_mul,mul_one,Function.comp_def,Pi.sub_apply,id_eq] using (h₁.sub h₂).div_const ε
  refine ⟨hD,?_⟩
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (hD x).differentiableAt,?_⟩
  change Continuous (deriv A)
  have he' : deriv A = fun x => (f (x+2*ε)-f (x+ε))/ε := funext (fun x => (hD x).deriv)
  rw [he']
  fun_prop
