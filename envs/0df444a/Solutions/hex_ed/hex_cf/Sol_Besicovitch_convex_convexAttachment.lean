-- Prove2me | solution 1 for Besicovitch.convex_convexAttachment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:53.232176+00:00
-- url     : https://prove2.me/submissions/41c56498-d8dc-4ab2-aa70-e9b33bebe81c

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
namespace Besicovitch
theorem _root_.solution (F V : Set E) :
    Convex ℝ (convexAttachment F V) :=
  (convex_convexHull ℝ (F ∩ diameterThickening 2 V)).closure
end Besicovitch
