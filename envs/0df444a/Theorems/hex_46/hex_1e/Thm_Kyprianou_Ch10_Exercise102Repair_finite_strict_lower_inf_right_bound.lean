-- Prove2me | Theorems.hex_46.hex_1e.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_lower_inf_right_bound
-- name    : Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:00:56.261806+00:00
-- url     : https://prove2.me/theorems/461e4c0a-2950-5239-b623-f42cfab8e60c
-- title:
--   A finite strict lower exit lands at or below its threshold
-- statement:
--   Approach the infimum of strictly lower observations from the right and use right continuity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t) (b : ℝ)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b} ≠ ⊤) :
    f (sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}).toNNReal ≤ b := by sorry
