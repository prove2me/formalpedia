-- Prove2me | Theorems.hex_26.hex_b6.Thm_stdSimplexAggregate_pos
-- name    : stdSimplexAggregate_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:56.396056+00:00
-- url     : https://prove2.me/theorems/26b6b8d9-1fb4-5054-bfd9-6724e26ef98e
-- title:
--   std Simplex Aggregate pos: std Simplex Aggregate pos
-- statement:
--   Aggregating positive parameters along a surjective partition gives positive parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L70-L84
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L70-L84

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity

theorem stdSimplexAggregate_pos {κ R : Type*} [Finite κ]
    [Semiring R] [PartialOrder R] [AddLeftStrictMono R] [IsOrderedCancelAddMonoid R]
    {f : ι → κ} (hf : Function.Surjective f)
    {u : ι → R} (hu : ∀ i, 0 < u i) :
    ∀ k, 0 < stdSimplexAggregate f u k := by sorry
