-- Prove2me | Theorems.hex_0d.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_measurable_rational_left_seam_test
-- name    : Kyprianou.Ch10.LampertiRepair.measurable_rational_left_seam_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:36:42.249609+00:00
-- url     : https://prove2.me/theorems/0d7dd147-3d2b-550d-9d20-4bb060b7f144
-- title:
--   The rational left-limit test at a measured seam is Borel measurable
-- statement:
--   Express the test using countable accuracy levels, windows and rational observations.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.measurable_rational_left_seam_test {E : Type*} [MeasurableSpace E]
    (a : E → ℝ≥0) (v : E → ℝ) (f : ℚ → E → ℝ)
    (ha : Measurable a) (hv : Measurable v) (hf : ∀ q, Measurable (f q)) :
    MeasurableSet {w | ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a w : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a w →
      dist (f q w) (v w) ≤ 1 / ((n : ℝ)+1)} := by sorry
