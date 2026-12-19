-- Prove2me | solution 1 for SimpleGraph.exists_isCutComp_of_not_connected
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:45.640487+00:00
-- url     : https://prove2.me/submissions/203a703e-b90d-4863-ad61-f680cf0f2b2d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Hc := H.induce ({c}ᶜ : Set V)
  let comp : Hc.ConnectedComponent := Hc.connectedComponentMk ⟨w, hwc⟩
  let S : Finset V := Finset.univ.filter fun u ↦ ∃ hu : u ≠ c, (⟨u, hu⟩ : ({c}ᶜ : Set V)) ∈ comp
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc, rfl⟩
  have hcS : c ∉ S := fun h ↦ let ⟨hc, _⟩ := (Finset.mem_filter.mp h).2; hc rfl
  have hex_out : ∃ z : V, z ≠ c ∧ z ∉ S := by
    by_contra hall; push Not at hall
    apply hnc
    have : Nonempty ({c}ᶜ : Set V) := ⟨⟨w, hwc⟩⟩
    exact Connected.mk fun a b ↦ ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp (hall a.1 a.2)).2.2.trans
        (Finset.mem_filter.mp (hall b.1 b.2)).2.2.symm)
  have hS_conn : (H.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨w, hwS⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb_ne, hb_c⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨p⟩ : Hc.Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
      ConnectedComponent.eq.mp (ha_c.trans hb_c.symm)
    have hwalk : ∀ {x y : ({c}ᶜ : Set V)} (q : Hc.Walk x y) (hx : x ∈ comp),
        (H.induce (S : Set V)).Reachable
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, hx⟩⟩
          ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2,
            (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans hx⟩⟩ := by
      intro x y q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons u v z huv r ih =>
        intro hu
        have hv : v ∈ comp := (comp.mem_supp_congr_adj huv).mp hu
        have hadjS : (H.induce (S : Set V)).Adj
            ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2, hu⟩⟩
            ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2, hv⟩⟩ := huv
        exact Reachable.trans (Adj.reachable hadjS) (ih hv)
    exact hwalk p ha_c
  refine ⟨S, hwS, ⟨⟨w, hwS⟩, hcS, hex_out, hS_conn, fun a ha b hab ↦ ?_⟩⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc,
      (comp.mem_supp_congr_adj (show Hc.Adj ⟨a, ha_ne⟩ ⟨b, hbc⟩ from hab)).mp ha_c⟩)
