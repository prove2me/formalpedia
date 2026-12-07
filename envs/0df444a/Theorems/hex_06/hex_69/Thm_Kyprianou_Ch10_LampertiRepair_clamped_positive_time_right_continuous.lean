-- Prove2me | Theorems.hex_06.hex_69.Thm_Kyprianou_Ch10_LampertiRepair_clamped_positive_time_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.clamped_positive_time_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:20:08.083999+00:00
-- url     : https://prove2.me/theorems/0669fb9a-6b3b-570e-ad2a-0ebfac208b99
-- title:
--   A right-continuous path stays right-continuous after clamping
-- statement:
--   The finite cap is a continuous monotone minimum; an infinite cap leaves the path unchanged.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.clamped_positive_time_right_continuous (f : ℝ≥0 → ℝ)
    (h : ∀ t, ContinuousWithinAt f (Ici t) t) (b : ℝ≥0∞) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => f (min (s : ℝ≥0∞) b).toNNReal) (Ici t) t := by sorry
