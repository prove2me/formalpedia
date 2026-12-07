-- Prove2me | Theorems.hex_47.hex_a4.Thm_Kyprianou_Ch10_LampertiRepair_joint_measurability_of_independent_splice_path
-- name    : Kyprianou.Ch10.LampertiRepair.joint_measurability_of_independent_splice_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:28:14.836657+00:00
-- url     : https://prove2.me/theorems/47a4925c-1802-5033-89ab-32f90cf6aabe
-- title:
--   The independently spliced path is jointly measurable
-- statement:
--   Use the measurable elapsed time on the post-splice event and the original population readout before it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.joint_measurability_of_independent_splice_path {Ω ξ β : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [MeasurableSpace β]
    (H : ℝ≥0 × Ω → β) (D : ℝ≥0 × ξ → β) (L : Ω → ℝ≥0∞)
    (hH : Measurable H) (hD : Measurable D) (hL : Measurable L) :
    Measurable (fun v : ℝ≥0 × (Ω × ξ) =>
      if L v.2.1 < (v.1 : ℝ≥0∞) then D (v.1 - (L v.2.1).toNNReal,v.2.2)
      else H (v.1,v.2.1)) := by sorry
