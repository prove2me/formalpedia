-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.weighted_arrival_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:54.088959+00:00
-- url     : https://prove2.me/submissions/4a56da26-70b6-49fe-b7f4-6594dd425f17

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal _root_.Classical
set_option autoImplicit false

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (K : Measure E) (Y : Ω → E) (hmY : Measurable Y)
    (w : Ω → ℝ≥0∞) (hmw : Measurable w)
    (hK : ∀ A : Set E, MeasurableSet A → K A = ∫⁻ ω, if Y ω ∈ A then w ω else 0 ∂P) :
    ∀ f : E → ℝ≥0∞, Measurable f → (∫⁻ y, f y ∂K) = ∫⁻ ω, w ω*f (Y ω) ∂P := by
  have H : K = (P.withDensity w).map Y := by
    ext1 A hA
    rw [hK A hA,Measure.map_apply hmY hA,withDensity_apply _ (hmY hA),
      ← lintegral_indicator (hmY hA)]
    congr 1
  intro f hf
  rw [H,lintegral_map hf hmY]
  have hmf : Measurable (fun ω => f (Y ω)) := hf.comp hmY
  exact lintegral_withDensity_eq_lintegral_mul _ hmw hmf
