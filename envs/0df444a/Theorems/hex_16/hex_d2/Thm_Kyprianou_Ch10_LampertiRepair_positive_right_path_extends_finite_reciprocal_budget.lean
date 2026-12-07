-- Prove2me | Theorems.hex_16.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_positive_right_path_extends_finite_reciprocal_budget
-- name    : Kyprianou.Ch10.LampertiRepair.positive_right_path_extends_finite_reciprocal_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:52:30.384483+00:00
-- url     : https://prove2.me/theorems/16d2431e-56e6-5fff-a6da-0505fe89368e
-- title:
--   A positive observation extends finite reciprocal occupation to its right
-- statement:
--   Right continuity gives a strictly positive lower bound on a short interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_right_path_extends_finite_reciprocal_budget (X : Time → ℝ) (b : Time)
    (hX : ContinuousWithinAt X (Ici b) b) (hb : 0 < X b)
    (hFin : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    ∃ c : Time, b < c ∧ Clock.reciprocal (fun t (_ : Unit) => X t) () c ≠ ⊤ := by sorry
