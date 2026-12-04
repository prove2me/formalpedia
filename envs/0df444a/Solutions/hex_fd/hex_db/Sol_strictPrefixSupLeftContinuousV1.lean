-- Prove2me | solution 1 for strictPrefixSupLeftContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:06:35.046449+00:00
-- url     : https://prove2.me/submissions/fee5324a-3c15-4589-b26b-1f129d0cf080

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {E : Type} [ConditionallyCompleteLinearOrder E] [TopologicalSpace E] [OrderTopology E]
    (f : NNReal → E) (A : Set NNReal) (h0 : 0 ∈ A) (t : NNReal)
    (ht : 0 < t) (hb : BddAbove {x | ∃ s ∈ A, s < t ∧ f s = x}) :
    Tendsto (fun u : NNReal => sSup {x | ∃ s ∈ A, s < u ∧ f s = x})
      (nhdsWithin t (Iio t)) (nhds (sSup {x | ∃ s ∈ A, s < t ∧ f s = x})) := by
  let D (u : NNReal) : Set E := {x | ∃ s ∈ A, s < u ∧ f s = x}
  have hne : (D t).Nonempty := ⟨f 0,0,h0,ht,rfl⟩
  change Tendsto (fun u => sSup (D u)) (nhdsWithin t (Iio t)) (nhds (sSup (D t)))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hbD,hab⟩ := exists_lt_of_lt_csSup hne ha
    obtain ⟨s,hs,hst,rfl⟩ := hbD
    have he : ∀ᶠ u in nhdsWithin t (Iio t), s < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)
    filter_upwards [he, self_mem_nhdsWithin] with u hsu hut
    have sub : D u ⊆ D t := fun _ ⟨v,hv,hvu,hf⟩ => ⟨v,hv,hvu.trans hut,hf⟩
    exact hab.trans_le (le_csSup (hb.mono sub) ⟨s,hs,hsu,rfl⟩)
  · intro a ha
    have he : ∀ᶠ u in nhdsWithin t (Iio t), 0 < u :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hut
    have sub : D u ⊆ D t := fun _ ⟨v,hv,hvu,hf⟩ => ⟨v,hv,hvu.trans hut,hf⟩
    have hNu : (D u).Nonempty := ⟨f 0,0,h0,hu,rfl⟩
    exact (csSup_le_csSup hb hNu sub).trans_lt ha
