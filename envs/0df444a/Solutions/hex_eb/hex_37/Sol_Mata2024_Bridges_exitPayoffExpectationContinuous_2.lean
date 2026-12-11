-- Prove2me | solution 2 for Mata2024.Bridges.exitPayoffExpectationContinuous
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:50:50.520133+00:00
-- url     : https://prove2.me/submissions/6af69360-1667-4e49-a6cc-43fb2dc984ed

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false


theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (Y : A→ℝ)
    (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V) (hmY : Measurable Y)
    (f : ℝ→ℝ) (hmf : Measurable f) (C : ℝ) (hf : ∀ y,‖f y‖≤C)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) (hc : ∀ᵐ a ∂μ,ContinuousAt f (x+Y a)) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then f (y+Y a) else 0 ∂μ) x := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun y =>
      (Measurable.ite (measurableSet_lt hmV (hmT y)) (hmf.comp (measurable_const.add hmY))
        measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun y => Eventually.of_forall fun a => ?_
    split_ifs
    · exact hf _
    · simpa using hC0
  · filter_upwards [hx, hV, hc] with a hxa hVa hca
    rcases lt_or_gt_of_ne hVa with h | h
    · have hcont : ContinuousAt (fun y => f (y + Y a)) x :=
        ContinuousAt.comp (g := f) hca (by fun_prop)
      refine hcont.congr ?_
      filter_upwards [hxa.eventually (lt_mem_nhds h)] with y hy
      rw [if_pos hy]
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [hxa.eventually (gt_mem_nhds h)] with y hy
      rw [if_neg (not_lt.2 hy.le)]
