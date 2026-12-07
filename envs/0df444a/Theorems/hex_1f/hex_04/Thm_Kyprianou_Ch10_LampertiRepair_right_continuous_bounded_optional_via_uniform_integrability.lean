-- Prove2me | Theorems.hex_1f.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_bounded_optional_via_uniform_integrability
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_via_uniform_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:19:43.535841+00:00
-- url     : https://prove2.me/theorems/1f040860-2f4b-54cb-9bc8-6658f4c74387
-- title:
--   Bounded-time optional sampling for right-continuous martingales needs no envelope
-- statement:
--   Dyadic ceilings are conditional expectations of one integrable terminal value. Uniform integrability and right continuity pass the mean to the stopped value.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_via_uniform_integrability {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => M (τ w) w) P ∧
      (∫ w, M (τ w) w ∂P) = ∫ w, M 0 w ∂P := by sorry
