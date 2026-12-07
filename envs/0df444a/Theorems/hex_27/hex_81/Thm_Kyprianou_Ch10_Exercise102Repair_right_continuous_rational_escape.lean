-- Prove2me | Theorems.hex_27.hex_81.Thm_Kyprianou_Ch10_Exercise102Repair_right_continuous_rational_escape
-- name    : Kyprianou.Ch10.Exercise102Repair.right_continuous_rational_escape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:02:23.11601+00:00
-- url     : https://prove2.me/theorems/2781c4d7-dd9d-5aca-a0c7-e25a459b1bf4
-- title:
--   Rational-time escape implies that a right-continuous path tends to infinity
-- statement:
--   A violation at any sufficiently late time would persist to a later rational and contradict the rational bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.right_continuous_rational_escape
    (Z : ℝ≥0 → ℝ) (hZ : ∀ t, ContinuousWithinAt Z (Ici t) t)
    (h : ∀ b : ℕ, ∃ q : ℚ, 0 < q ∧ ∀ r : ℚ, q ≤ r →
      (b : ℝ) < Z (Real.toNNReal (r : ℝ))) :
    Tendsto Z atTop atTop := by sorry
