-- Prove2me | Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
-- name    : Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:09:41.827129+00:00
-- url     : https://prove2.me/theorems/475bdb7c-1e53-5da1-8e78-982d90c48015
-- title:
--   Right-open path observations are detected at positive rational times
-- statement:
--   Use right continuity to retain membership in an open neighbourhood and density of positive rationals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
    (Z : ℝ≥0 → ℝ) (hZ : ∀ t, ContinuousWithinAt Z (Ici t) t)
    (t : ℝ≥0) (U : Set ℝ) (hU : IsOpen U) (h : Z t ∈ U) :
    ∃ q : ℚ, 0 < q ∧ (t : ℝ) < (q : ℝ) ∧ Z (Real.toNNReal (q : ℝ)) ∈ U := by sorry
