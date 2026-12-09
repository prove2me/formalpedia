-- Prove2me | solution 1 for Noba2021.Bridges.boundedConvolutionContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:46:55.47915+00:00
-- url     : https://prove2.me/submissions/0465ffce-52e1-40e1-93cc-a8c9098dd5df

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (hf : Integrable f) (hg : Measurable g)
    (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) (E : Set ℝ) (hE : E.Countable)
    (hgc : ∀ t ∉ E, ContinuousAt g t) :
    Continuous (fun x => ∫ t : ℝ, f t * g (x-t)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y => hf.aestronglyMeasurable.mul
      (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun t => ?_)
    (hf.norm.mul_const C) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (y-t)) (norm_nonneg _)
  · have hc : {t : ℝ | x-t ∈ E}.Countable :=
      hE.preimage (fun a b hab => by linarith)
    have hnull : volume {t : ℝ | x-t ∈ E} = 0 := hc.measure_zero _
    have hae : ∀ᵐ t : ℝ ∂volume, x-t ∉ E :=
      ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hae] with t ht
    have hh : ContinuousAt (fun y : ℝ => y-t) x := by fun_prop
    have hc' : ContinuousAt (g ∘ (fun y : ℝ => y-t)) x :=
      ContinuousAt.comp (f := fun y : ℝ => y-t) (g := g) (hgc (x-t) ht) hh
    exact continuousAt_const.mul hc' 
