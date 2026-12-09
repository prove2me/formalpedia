-- Prove2me | solution 1 for Noba2021.Bridges.measurableIntegralCompletion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:24.504799+00:00
-- url     : https://prove2.me/submissions/13139743-e3a7-498a-994d-37c16abd52ae

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) :
    (∫ ω,f ω ∂P.completion)=(∫ ω,f ω ∂P) := by
  let m' : MeasurableSpace Ω := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
  have hm : m ≤ m' := fun s hs => hs.nullMeasurableSet
  let Q : @Measure Ω m' := P.completion
  have he : @Measure.trim Ω m m' Q hm=P := by
    apply @Measure.ext Ω m
    intro s hs
    rw [trim_measurableSet_eq hm hs]
    exact Measure.completion_apply P s
  have H := integral_trim (μ:=Q) hm hf.stronglyMeasurable
  rw [he] at H
  exact H
