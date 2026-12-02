-- Prove2me | solution 1 for Besicovitch.isCompact_closure_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:15.673781+00:00
-- url     : https://prove2.me/submissions/ddb680c3-b699-45f4-821b-67d5306e80a1

module
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
namespace Besicovitch
theorem _root_.solution {s : Set E} (hs : IsCompact s) :
    IsCompact (closure (convexHull ℝ s)) :=
  (totallyBounded_convexHull.mpr hs.totallyBounded).closure.isCompact_of_isClosed isClosed_closure
end Besicovitch
