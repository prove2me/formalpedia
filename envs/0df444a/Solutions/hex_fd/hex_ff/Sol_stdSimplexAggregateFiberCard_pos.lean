-- Prove2me | solution 1 for stdSimplexAggregateFiberCard_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:52.224329+00:00
-- url     : https://prove2.me/submissions/7b320d7d-8ab4-4231-8d3a-aa898847ec52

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
theorem _root_.solution {κ : Type*} {f : ι → κ}
    (hf : Function.Surjective f) (k : κ) :
    0 < stdSimplexAggregateFiberCard f k := by
  unfold stdSimplexAggregateFiberCard
  exact Fintype.card_pos_iff.mpr <| by
    obtain ⟨i, hi⟩ := hf k
    exact ⟨⟨i, hi⟩⟩
