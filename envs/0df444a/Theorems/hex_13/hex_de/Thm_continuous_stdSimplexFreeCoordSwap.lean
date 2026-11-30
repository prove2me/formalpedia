-- Prove2me | Theorems.hex_13.hex_de.Thm_continuous_stdSimplexFreeCoordSwap
-- name    : continuous_stdSimplexFreeCoordSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:30.354001+00:00
-- url     : https://prove2.me/theorems/13debff9-c0ba-526f-a718-039fa60c6c89
-- title:
--   continuous std Simplex Free Coord Swap: continuous std Simplex Free Coord Swap
-- statement:
--   The free-coordinate swap is continuous over the reals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L483-L489
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L483-L489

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

theorem continuous_stdSimplexFreeCoordSwap (i j : ι) (hij : i ≠ j) :
    Continuous (stdSimplexFreeCoordSwap (R := ℝ) i j hij) := by sorry
