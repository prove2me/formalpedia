-- Prove2me | Theorems.hex_01.hex_cd.Thm_Besicovitch_density_sum_lt_one_add_leakage_mul_ediam
-- name    : Besicovitch.density_sum_lt_one_add_leakage_mul_ediam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:28.887733+00:00
-- url     : https://prove2.me/theorems/01cd91b2-0b9e-5298-a48d-1404d144c1b0
-- title:
--   Besicovitch: density sum lt one add leakage mul ediam
-- statement:
--   Density, straightness, and a leakage bound control the total supported radius.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L158-L205
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L158-L205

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

theorem Besicovitch.density_sum_lt_one_add_leakage_mul_ediam {support : Finset SixPointIndex}
    (hsupport : support.Nonempty) (center : support → X)
    (radius : support → ℝ) (e : SixPointColor → Set X)
    (μ : Measure X) {β scale : ℝ} {leakage : ℝ≥0∞}
    (hβ : 0 ≤ β) (he : ∀ color, (e color).Nonempty)
    (hcenter : ∀ i, center i ∈ e i.1.1) (hradius_pos : ∀ i, 0 < radius i)
    (hradius_lt : ∀ i, radius i < scale)
    (hradius_le : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal)
    (hdisjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j)))
    (hdensity : ∀ x ∈ e .red ∪ e .blue, ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * β * r) < μ (Metric.ball x r)) (hμ : IsStraightMeasure μ)
    (hleakage : μ (finiteBallUnion support center radius \ (e .red ∪ e .blue)) ≤
      leakage * Metric.ediam (finiteBallUnion support center radius)) :
    ENNReal.ofReal (2 * β * ∑ i : support, radius i) <
      (1 + leakage) * Metric.ediam (finiteBallUnion support center radius) := by sorry
