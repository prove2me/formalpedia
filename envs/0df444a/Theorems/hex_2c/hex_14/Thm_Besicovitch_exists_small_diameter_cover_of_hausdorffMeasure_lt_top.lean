-- Prove2me | Theorems.hex_2c.hex_14.Thm_Besicovitch_exists_small_diameter_cover_of_hausdorffMeasure_lt_top
-- name    : Besicovitch.exists_small_diameter_cover_of_hausdorffMeasure_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:17.778897+00:00
-- url     : https://prove2.me/theorems/2c142b74-97fe-55d0-9cac-3549abbb8786
-- title:
--   Besicovitch: exists small diameter cover of hausdorff Measure lt top
-- statement:
--   A set of finite Hausdorff one-measure has countable covers of arbitrarily small diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/HausdorffSeparable.lean#L32-L42
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/HausdorffSeparable.lean#L32-L42

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_79.hex_1e.Def_Besicovitch_Measure_HausdorffSeparable
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.exists_small_diameter_cover_of_hausdorffMeasure_lt_top {s : Set X}
    (hs : μH[1] s < ∞) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ t : ℕ → Set X,
      s ⊆ ⋃ n, t n ∧ ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal epsilon := by sorry
