-- Prove2me | Theorems.hex_31.hex_28.Thm_Kyprianou_Ch05_jointRationalDelayedHitApproxMeasurableV1
-- name    : Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:57:51.352496+00:00
-- url     : https://prove2.me/theorems/31280a6c-3b3d-4aa9-a325-a8781e69f695
-- title:
--   Jointly measurable rational approximation of positive hitting times
-- statement:
--   All positive delayed open-neighbourhood hitting-time approximations use only countably many rational coordinates and are jointly measurable in the target level and path.
-- source:
--   Kyprianou (2006), Chapter 3 hitting times; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1 :
    Measurable (fun p : ℝ × (ℝ≥0 → ℝ) =>
      ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
        if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
          |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : ℝ≥0∞) else ⊤) := by sorry
