-- Prove2me | solution 1 for DepthOneCSS.lemma_1_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:37:28.039335+00:00
-- url     : https://prove2.me/submissions/d2d0386c-dc14-495f-8dce-9a347c78c07d

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling


open Finset Matrix Complex

namespace DepthOneCSS

lemma lemma_1_disjoint_private_eq {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
    [DecidableEq κ] (M : Matrix σ κ (ZMod 2)) {i i' : σ} {x : σ ⊕ κ}
    (hx : x ∈ privateQubits M i) (hx' : x ∈ privateQubits M i') : i = i' := by
  unfold privateQubits at hx hx'
  rw [Finset.mem_filter] at hx hx'
  by_contra h
  exact hx.2 i' (Ne.symm h) hx'.1

end DepthOneCSS

open Finset DepthOneCSS in
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) {n : ℕ} (L : Fin n → Finset σ) :
    ((∃ c : Fin n → σ → σ ⊕ κ, (∀ j, ∀ i ∈ L j, c j i ∈ privateQubits M i) ∧
        ∀ j j', j ≠ j' → Disjoint ((L j).image (c j)) ((L j').image (c j'))) ↔
      ∀ i, (univ.filter fun j => i ∈ L j).card ≤ (privateQubits M i).card) ∧
    (SetsDisjoint M → ∀ i, privateQubits M i = setF M i) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc, hd⟩ i
    refine Finset.card_le_card_of_injOn (fun j => c j i) ?_ ?_
    · intro j hj
      exact hc j i (Finset.mem_filter.1 hj).2
    · intro j hj j' hj' he
      by_contra hne
      have hj := (Finset.mem_filter.1 hj).2
      have hj' := (Finset.mem_filter.1 hj').2
      exact Finset.disjoint_left.1 (hd j j' hne) (Finset.mem_image_of_mem _ hj)
        (by rw [Finset.mem_image]; exact ⟨i, hj', he.symm⟩)
  · intro h
    have he : ∀ i, Nonempty ((univ.filter fun j => i ∈ L j) ↪ privateQubits M i) := fun i =>
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact h i)
    let e := fun i => (he i).some
    refine ⟨fun j i => if hj : i ∈ L j then
      (e i ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩).1 else Sum.inl i, ?_, ?_⟩
    · intro j i hi
      simp only [hi, dite_true]
      exact (e i _).2
    · intro j j' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', hi', hx⟩ := hx'
      simp only [hi, hi', dite_true] at hx
      have h1 := (e i ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩).2
      have h2 := (e i' ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩⟩).2
      rw [hx] at h2
      have hii := lemma_1_disjoint_private_eq M h1 h2
      subst hii
      have := (e i).injective (Subtype.ext hx)
      exact hne (congrArg Subtype.val this).symm
  · intro hD i
    unfold privateQubits
    refine Finset.filter_true_of_mem ?_
    intro x hx j hj hxj
    unfold setF at hx hxj
    rw [Finset.mem_insert, Finset.mem_map] at hx hxj
    rcases hx with rfl | ⟨q, hq, rfl⟩
    · rcases hxj with h | ⟨q, _, h⟩
      · exact hj (Sum.inl_injective h).symm
      · simp at h
    · rcases hxj with h | ⟨q', hq', h⟩
      · simp at h
      · simp only [Function.Embedding.inr_apply, Sum.inr.injEq] at h
        subst h
        exact hj (hD q' j i (Finset.mem_filter.1 hq').2 (Finset.mem_filter.1 hq).2)
