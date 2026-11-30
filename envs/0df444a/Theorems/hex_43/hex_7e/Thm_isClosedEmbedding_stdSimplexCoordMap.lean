-- Prove2me | Theorems.hex_43.hex_7e.Thm_isClosedEmbedding_stdSimplexCoordMap
-- name    : isClosedEmbedding_stdSimplexCoordMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:12:19.275666+00:00
-- url     : https://prove2.me/theorems/437e7445-1382-4079-bd65-bc097b2cf396
-- title:
--   is Closed Embedding std Simplex Coord Map: is Closed Embedding std Simplex Coord Map
-- statement:
--   The real coordinate map gives a closed embedding.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L515-L518
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L515-L518

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity

theorem isClosedEmbedding_stdSimplexCoordMap (i : ι) :
    Topology.IsClosedEmbedding (stdSimplexCoordMap (R := ℝ) i) := by sorry
