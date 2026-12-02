-- Prove2me | Theorems.hex_0b.hex_4b.Thm_Besicovitch_Example_eventually_ofReal_le_hausdorffMeasure_inter_ball
-- name    : Besicovitch.Example.eventually_ofReal_le_hausdorffMeasure_inter_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:54.259612+00:00
-- url     : https://prove2.me/theorems/0b4bfd2c-c5b1-5ccb-9d7f-7cf5718eae90
-- title:
--   Example: eventually of Real le hausdorff Measure inter ball
-- statement:
--   **The key estimate.** For every `θ < 1` and every sufficiently small `r`, the ball of radius
--   `r` about the interior graph point `graphMap x` meets the graph in a set of Hausdorff measure at
--   least `θ * r`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L72-L135
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L72-L135

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.eventually_ofReal_le_hausdorffMeasure_inter_ball {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (θ * r) ≤ μH[1] (besicovitchSet ∩ Metric.ball (graphMap x) r) := by sorry
