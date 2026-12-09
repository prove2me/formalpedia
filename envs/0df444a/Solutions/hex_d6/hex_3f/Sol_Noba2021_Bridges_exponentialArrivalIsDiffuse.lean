-- Prove2me | solution 1 for Noba2021.Bridges.exponentialArrivalIsDiffuse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:09:24.403227+00:00
-- url     : https://prove2.me/submissions/cff2a5df-85b6-4836-83e5-6f5bc38b6090

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution (r : ℝ) : NullSingletonClass (expMeasure r) := by
  constructor
  intro t
  unfold expMeasure
  exact withDensity_absolutelyContinuous _ _ (measure_singleton t)
