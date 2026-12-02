-- Prove2me | Theorems.hex_31.hex_5b.Thm_Besicovitch_sum_measure_ball_le_union_add_leakage
-- name    : Besicovitch.sum_measure_ball_le_union_add_leakage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:28.868036+00:00
-- url     : https://prove2.me/theorems/315b8869-3025-50b0-a1ef-bdce5b45cabe
-- title:
--   Besicovitch: sum measure ball le union add leakage
-- statement:
--   The total ball mass is bounded by the union mass plus the mass outside both center sets.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L121-L155
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L121-L155

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open Besicovitch
variable {X : Type*} [MetricSpace X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.sum_measure_ball_le_union_add_leakage {support : Finset SixPointIndex}
    (center : support → X) (radius : support → ℝ)
    (e : SixPointColor → Set X)
    (μ : Measure X) (he : ∀ color, (e color).Nonempty)
    (hcenter : ∀ i, center i ∈ e i.1.1)
    (hradius : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j))) :
    (∑ i : support, μ (Metric.ball (center i) (radius i))) ≤
      μ (finiteBallUnion support center radius) +
        μ (finiteBallUnion support center radius \ (e .red ∪ e .blue)) := by sorry
