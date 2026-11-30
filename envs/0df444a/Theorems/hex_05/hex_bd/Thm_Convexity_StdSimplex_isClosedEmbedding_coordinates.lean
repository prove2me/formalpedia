-- Prove2me | Theorems.hex_05.hex_bd.Thm_Convexity_StdSimplex_isClosedEmbedding_coordinates
-- name    : Convexity.StdSimplex.isClosedEmbedding_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:16.534228+00:00
-- url     : https://prove2.me/theorems/05bdc3f6-04ff-56cb-ab01-79cb89205a9e
-- title:
--   Std Simplex: is Closed Embedding coordinates
-- statement:
--   The Std Simplex construction uses the is Closed Embedding coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L136-L139
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L136-L139

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Classical
open Convexity Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.isClosedEmbedding_coordinates [TopologicalSpace R] [OrderClosedTopology R]
    [ContinuousAdd R] : Topology.IsClosedEmbedding (coordinates (R := R) (ι := ι)) := by sorry
