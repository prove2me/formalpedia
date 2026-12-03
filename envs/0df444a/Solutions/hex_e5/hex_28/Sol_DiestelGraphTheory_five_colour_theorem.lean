-- Prove2me | solution 1 for DiestelGraphTheory.five_colour_theorem
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:15:40.050871+00:00
-- url     : https://prove2.me/submissions/75c2d4f7-fcda-4ee1-aaad-237b751f688e

import Theorems.hex_e2.hex_0a.Thm_DiestelGraphTheory_plane_exists_degree_le_five
import Theorems.hex_57.hex_d4.Thm_DiestelGraphTheory_planar_induce
import Theorems.hex_00.hex_80.Thm_DiestelGraphTheory_planar_extend_five_coloring

open Set DiestelGraphTheory

private theorem planar_low_degree {V : Type*} [Nonempty V] (G : SimpleGraph V) (hG : IsPlanar G) :
    ∃ v : V, Nat.card (G.neighborSet v) ≤ 5 := by
  obtain ⟨H, ⟨e⟩⟩ := hG
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := plane_exists_degree_le_five H ⟨(e a).val, (e a).property⟩
  let v := e.symm w
  have hv : e v = w := e.apply_symm_apply w
  let f : G.neighborSet v ≃ H.toSimpleGraph.neighborSet w :=
    { toFun := fun x => ⟨e x.val, hv ▸ (SimpleGraph.Iso.map_adj_iff e).mpr x.property⟩
      invFun := fun x => ⟨e.symm x.val, (SimpleGraph.Iso.map_adj_iff e.symm).mpr x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  exact ⟨v, (Nat.card_congr f).trans_le hw⟩

universe u

theorem solution {V : Type u} [Finite V] (G : SimpleGraph V) (hG : IsPlanar G) :
    G.Colorable 5 := by
  classical
  suffices aux : ∀ (n : Nat) (W : Type u) [Finite W] (K : SimpleGraph W),
      Nat.card W = n → IsPlanar K → K.Colorable 5 from
    aux (Nat.card V) V G rfl hG
  intro n
  refine Nat.strongRecOn n ?_
  intro m ih W inst K hm hK
  by_cases hn : Nonempty W
  · letI : Nonempty W := hn
    obtain ⟨v, hv⟩ := planar_low_degree K hK
    let s : Set W := {v}ᶜ
    letI : Fintype W := Fintype.ofFinite W
    letI : Fintype s := Fintype.ofFinite s
    have hlt : Nat.card s < m := by
      rw [← hm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := v) (by simp [s])
    exact planar_extend_five_coloring K hK v hv
      (ih (Nat.card s) hlt s (K.induce s) rfl (planar_induce K hK s))
  · letI : IsEmpty W := not_nonempty_iff.mp hn
    exact SimpleGraph.Colorable.of_isEmpty (G := K) 5
