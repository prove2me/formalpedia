-- Prove2me | Theorems.hex_06.hex_a2.Thm_Kyprianou_Ch10_Exercise102Repair_open_closed_supremum_of_continuous_running_sup
-- name    : Kyprianou.Ch10.Exercise102Repair.open_closed_supremum_of_continuous_running_sup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:34:17.206581+00:00
-- url     : https://prove2.me/theorems/06a2eb6c-2b3b-5fb2-80b3-6d1ebf900710
-- title:
--   Open and closed suprema agree at a positive continuity time
-- statement:
--   Approach the time from the left and bound every earlier closed supremum by the open one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.open_closed_supremum_of_continuous_running_sup (f : ℝ≥0 → ℝ≥0∞)
    (t : ℝ≥0) (ht : 0 < t)
    (hC : ContinuousAt (fun r : ℝ≥0 => sSup (f '' Iic r)) t) :
    sSup (f '' Iio t) = sSup (f '' Iic t) := by sorry
