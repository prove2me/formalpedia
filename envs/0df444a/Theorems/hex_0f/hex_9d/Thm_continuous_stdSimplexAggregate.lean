-- Prove2me | Theorems.hex_0f.hex_9d.Thm_continuous_stdSimplexAggregate
-- name    : continuous_stdSimplexAggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:15.906952+00:00
-- url     : https://prove2.me/theorems/0f9d6873-28cd-4d5a-a3bb-0dd35a6c20ad
-- title:
--   continuous std Simplex Aggregate: continuous std Simplex Aggregate
-- statement:
--   Aggregation is continuous whenever addition in the coefficient semiring is continuous.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L46-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L46-L49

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

theorem continuous_stdSimplexAggregate {κ R : Type*} [Finite κ] [Semiring R]
    [TopologicalSpace R] [ContinuousAdd R] (f : ι → κ) :
    Continuous (stdSimplexAggregate (R := R) f) := by sorry
