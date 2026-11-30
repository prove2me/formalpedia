-- Prove2me | solution 1 for closure_range_eq_closure_denseSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:52:14.907979+00:00
-- url     : https://prove2.me/submissions/4df05023-6d2c-4976-869c-7dd1feba9ae7

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup

set_option autoImplicit false
universe u v
open TopologicalSpace
theorem _root_.solution {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) :
  closure (Set.range f) = closure (Set.range (f ∘ denseSeq X)) := by
  rw [Set.range_comp f (denseSeq X)]
  apply Set.Subset.antisymm
  · have : Dense (Set.range (denseSeq X)) := denseRange_denseSeq X
    have := hf.range_subset_closure_image_dense this
    exact closure_minimal this isClosed_closure
  · apply closure_mono
    exact Set.image_subset_range f (Set.range (denseSeq X))
