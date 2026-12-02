-- Prove2me | Theorems.hex_39.hex_81.Thm_Besicovitch_IsStraightMeasure_measure_closedBall_le
-- name    : Besicovitch.IsStraightMeasure.measure_closedBall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:13.676227+00:00
-- url     : https://prove2.me/theorems/3981d2df-6645-520d-9dbf-a3316cb61c0c
-- title:
--   Is Straight Measure: measure closed Ball le
-- statement:
--   A straight measure assigns at most `2r` mass to a closed ball of radius `r`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/StraightDifferentiation.lean#L33-L41
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/StraightDifferentiation.lean#L33-L41

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.IsStraightMeasure.measure_closedBall_le {mu : Measure X}
    (hmu : IsStraightMeasure mu) (z : X) (r : ℝ) :
    mu (Metric.closedBall z r) ≤ ENNReal.ofReal (2 * r) := by sorry
