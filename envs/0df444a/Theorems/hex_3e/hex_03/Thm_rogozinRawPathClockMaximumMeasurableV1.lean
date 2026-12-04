-- Prove2me | Theorems.hex_3e.hex_03.Thm_rogozinRawPathClockMaximumMeasurableV1
-- name    : rogozinRawPathClockMaximumMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:03:41.002612+00:00
-- url     : https://prove2.me/theorems/3e0307f1-322d-5642-b958-a08a332633d2
-- title:
--   A countably measurable raw coordinate test for the running maximum
-- statement:
--   Use countably many rational evaluations before slightly enlarged horizons. Their decreasing suprema recover the nonnegative part of the path maximum for every fixed horizon of a right-continuous path bounded above on that interval.
-- source:
--   Kyprianou (2006), Chapter 7, Exercises 7.4 and 7.7

import Theorems.hex_e2.hex_23.Thm_Kyprianou_Ch03_expClockRationalBetweenV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinRawPathClockMaximumMeasurableV1 :
    ∃ G : NNReal × (NNReal → ℝ) → ENNReal,
      Measurable G ∧ ∀ (t : NNReal) (f : NNReal → ℝ),
        (∀ s : NNReal, ContinuousWithinAt f (Ici s) s) →
        BddAbove (f '' Iic t) →
        G (t,f) = ENNReal.ofReal (sSup (f '' Iic t)) := by sorry
