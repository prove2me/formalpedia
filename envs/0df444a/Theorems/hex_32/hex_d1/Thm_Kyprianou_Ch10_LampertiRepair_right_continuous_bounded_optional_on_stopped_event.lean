-- Prove2me | Theorems.hex_32.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_bounded_optional_on_stopped_event
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_on_stopped_event
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:34.354275+00:00
-- url     : https://prove2.me/theorems/32d1f7dd-2998-5c0f-bb88-7f308bd4180d
-- title:
--   Optional sampling on an event known at the earlier time
-- statement:
--   Use the piecewise stopping time to compare the two means on the observed event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

universe u

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_on_stopped_event {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (σ τ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun w => (σ w : WithTop ℝ≥0)))
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (hστ : ∀ w, σ w ≤ τ w) (T : ℝ≥0) (hT : ∀ w, τ w ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ w in A, M (σ w) w ∂P) = ∫ w in A, M (τ w) w ∂P := by
  sorry
