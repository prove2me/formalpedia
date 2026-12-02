-- Prove2me | Theorems.hex_28.hex_5d.Thm_Besicovitch_convexAttachment_subset_diameterThickening_three
-- name    : Besicovitch.convexAttachment_subset_diameterThickening_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:21.977809+00:00
-- url     : https://prove2.me/theorems/285dd575-956a-54f1-a9a9-799b9bb7ac70
-- title:
--   Besicovitch: convex Attachment subset diameter Thickening three
-- statement:
--   For a positive-diameter convex hole, its attachment lies in the three-diameter enlargement.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L85-L100
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ConvexAttachment.lean#L85-L100

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.convexAttachment_subset_diameterThickening_three {F V : Set E}
    (hV_convex : Convex ℝ V) (hdiam : 0 < Metric.diam V) :
    convexAttachment F V ⊆ diameterThickening 3 V := by sorry
