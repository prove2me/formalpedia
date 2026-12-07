-- Prove2me | Theorems.hex_25.hex_05.Thm_Kyprianou_Ch10_Bridges_closed_clock_cutoff_measurable_in_later_history
-- name    : Kyprianou.Ch10.Bridges.closed_clock_cutoff_measurable_in_later_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:05:49.811865+00:00
-- url     : https://prove2.me/theorems/25059431-fd0a-5d6e-a1cd-32fbd84d2519
-- title:
--   A closed clock cutoff is measurable strictly after its threshold
-- statement:
--   Write the closed cutoff as the intersection of strict rational cutoffs before the observation time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.closed_clock_cutoff_measurable_in_later_history
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (a r : ℝ≥0) (har : a < r) :
    MeasurableSet[F r] {w | σ w ≤ (a : ℝ≥0∞)} := by sorry
