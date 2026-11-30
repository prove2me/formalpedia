-- Prove2me | Theorems.hex_1f.hex_c0.Thm_injective_stdSimplexCoordMap
-- name    : injective_stdSimplexCoordMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:23.883762+00:00
-- url     : https://prove2.me/theorems/1fc07584-58db-456a-aba9-5aea46542c32
-- title:
--   injective std Simplex Coord Map: injective std Simplex Coord Map
-- statement:
--   The coordinate map is injective.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L386-L390
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L386-L390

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
variable [CommRing R]

theorem injective_stdSimplexCoordMap (i : ι) :
    Function.Injective (stdSimplexCoordMap (R := R) i) := by sorry
