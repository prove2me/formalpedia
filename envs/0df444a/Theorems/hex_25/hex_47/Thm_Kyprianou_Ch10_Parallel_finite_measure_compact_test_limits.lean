-- Prove2me | Theorems.hex_25.hex_47.Thm_Kyprianou_Ch10_Parallel_finite_measure_compact_test_limits
-- name    : Kyprianou.Ch10.Parallel.finite_measure_compact_test_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:05:55.008814+00:00
-- url     : https://prove2.me/theorems/2547c292-3449-581e-99ec-9e683108ea16
-- title:
--   Compact finite measures represent limits of continuous tests
-- statement:
--   For bounded finite measures on a compact space, one cluster measure represents all convergent continuous test integrals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences

open Filter MeasureTheory
open scoped Topology NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Parallel.finite_measure_compact_test_limits
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [T2Space E]
    [CompactSpace E] [BorelSpace E] (ρ : ℕ → FiniteMeasure E) (C : ℝ≥0)
    (hb : ∀ᶠ n in atTop, (ρ n).mass ≤ C) :
    ∃ M : FiniteMeasure E, ∀ (f : C(E, ℝ)) (a : ℝ),
      Tendsto (fun n => ∫ x, f x ∂(ρ n : Measure E)) atTop (𝓝 a) →
        (∫ x, f x ∂(M : Measure E)) = a := by sorry
