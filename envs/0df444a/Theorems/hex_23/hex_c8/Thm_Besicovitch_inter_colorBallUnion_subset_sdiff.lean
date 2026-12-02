-- Prove2me | Theorems.hex_23.hex_c8.Thm_Besicovitch_inter_colorBallUnion_subset_sdiff
-- name    : Besicovitch.inter_colorBallUnion_subset_sdiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:51:24.034987+00:00
-- url     : https://prove2.me/theorems/23c837aa-d951-5588-89a4-4e3ec06ee3c6
-- title:
--   Besicovitch: inter color Ball Union subset sdiff
-- statement:
--   Red-blue ball overlap lies outside both center sets.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L97-L118
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean#L97-L118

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
omit [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.inter_colorBallUnion_subset_sdiff {support : Finset SixPointIndex}
    (center : support → X) (radius : support → ℝ)
    (e : SixPointColor → Set X)
    (he : ∀ color, (e color).Nonempty) (hcenter : ∀ i, center i ∈ e i.1.1)
    (hradius : ∀ i, radius i ≤ (setEDist (e .red) (e .blue)).toReal) :
    colorBallUnion support center radius .red ∩ colorBallUnion support center radius .blue ⊆
      finiteBallUnion support center radius \ (e .red ∪ e .blue) := by sorry
