-- Prove2me | solution 1 for GalazkaWdowicka2026.ordinary
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:00:25.399501+00:00
-- url     : https://prove2.me/submissions/d1a011af-4a57-4e10-8e9c-cb38463938ed

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026
open Finset

variable {V : Type*} {H : SimpleGraph V} {r : V → ℕ}

lemma adj_leaf (q : Σ v, Fin (r v)) (y : CV H r) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl q))) y ↔ y = Sum.inr (Sum.inl q) := by
  rcases y with v | p | p | e
  · simp [corona, crel, SimpleGraph.fromRel_adj]
  · simp only [corona, crel, SimpleGraph.fromRel_adj, Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨-, h | h⟩ <;> simp_all
    · rintro rfl; simp
  · simp [corona, crel, SimpleGraph.fromRel_adj]
  · simp [corona, crel, SimpleGraph.fromRel_adj]

lemma adj_w (e : H.edgeSet) (y : CV H r) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) y ↔ ∃ v ∈ (e : Sym2 V), y = Sum.inl v := by
  rcases y with v | p | p | e <;> simp [corona, crel, SimpleGraph.fromRel_adj]

lemma adj_base_mid (v : V) (q : Σ v, Fin (r v)) :
    (corona H r).Adj (Sum.inl v) (Sum.inr (Sum.inl q)) ↔ q.1 = v := by
  simp [corona, crel, SimpleGraph.fromRel_adj]

lemma dom_lower {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : V → ℕ} (D : Finset (CV H r)) (hD : IsDominating (corona H r) D) :
    R r + coverNum H ≤ D.card := by
  classical
  set B := D.toLeft
  set A := D.toRight.toLeft
  set L := D.toRight.toRight.toLeft
  set E := D.toRight.toRight.toRight
  have hcard : D.card = B.card + (A.card + (L.card + E.card)) := by
    rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight, card_toLeft_add_card_toRight]
  have hR : R r ≤ A.card + L.card := by
    have h1 : R r = (univ : Finset (Σ v, Fin (r v))).card := by
      simp [R, Fintype.card_sigma]
    have h2 : (univ : Finset (Σ v, Fin (r v))) ⊆ A ∪ L := by
      intro q _
      rw [mem_union]
      by_cases hm : (Sum.inr (Sum.inl q) : CV H r) ∈ D
      · left; simpa [A] using hm
      · right
        by_contra hl
        have hl' : (Sum.inr (Sum.inr (Sum.inl q)) : CV H r) ∉ D := by simpa [L] using hl
        obtain ⟨y, hy, hadj⟩ := hD _ hl'
        rw [adj_leaf] at hadj
        exact hm (hadj ▸ hy)
    rw [h1]
    exact (card_le_card h2).trans (card_union_le _ _)
  let X := B ∪ E.image (fun e : H.edgeSet => (e : Sym2 V).out.1)
  have hX : IsVertexCover H X := by
    intro e he
    by_cases hE : (⟨e, he⟩ : H.edgeSet) ∈ E
    · exact ⟨e.out.1, mem_union_right _ (mem_image.mpr ⟨_, hE, rfl⟩), Sym2.out_fst_mem e⟩
    · have hw : (Sum.inr (Sum.inr (Sum.inr ⟨e, he⟩)) : CV H r) ∉ D := by simpa [E] using hE
      obtain ⟨y, hy, hadj⟩ := hD _ hw
      rw [adj_w] at hadj
      obtain ⟨v, hv, rfl⟩ := hadj
      exact ⟨v, mem_union_left _ (by simpa [B] using hy), hv⟩
  have hc : coverNum H ≤ X.card := Nat.sInf_le ⟨X, hX, rfl⟩
  have hXc : X.card ≤ B.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

lemma dom_upper {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {r : V → ℕ} (hr : ∀ v, 1 ≤ r v) : domNum (corona H r) ≤ R r + coverNum H := by
  classical
  have hne : {k | ∃ C : Finset V, IsVertexCover H C ∧ C.card = k}.Nonempty :=
    ⟨_, univ, fun e _ => ⟨e.out.1, mem_univ _, Sym2.out_fst_mem e⟩, rfl⟩
  obtain ⟨C, hC, hCc⟩ := Nat.sInf_mem hne
  let D : Finset (CV H r) := C.disjSum (univ.disjSum ∅)
  have hDc : D.card = R r + coverNum H := by
    simp only [D, card_disjSum, card_univ, card_empty, Fintype.card_sigma, Fintype.card_fin, R]
    rw [coverNum, ← hCc]; ring
  have hD : IsDominating (corona H r) D := by
    intro x hx
    rcases x with v | q | q | e
    · refine ⟨Sum.inr (Sum.inl ⟨v, ⟨0, hr v⟩⟩), by simp [D], ?_⟩
      rw [adj_base_mid]
    · exact absurd (by simp [D]) hx
    · exact ⟨Sum.inr (Sum.inl q), by simp [D], (adj_leaf q _).mpr rfl⟩
    · obtain ⟨v, hv, hve⟩ := hC e e.2
      exact ⟨Sum.inl v, by simpa [D] using hv, (adj_w e _).mpr ⟨v, hve, rfl⟩⟩
  rw [← hDc]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

end GalazkaWdowicka2026

open GalazkaWdowicka2026 Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    domNum (corona H r) = R r + coverNum H := by
  refine le_antisymm (dom_upper hr) ?_
  have hne : {k | ∃ D : Finset (CV H r), IsDominating (corona H r) D ∧ D.card = k}.Nonempty :=
    ⟨_, univ, fun x hx => absurd (mem_univ x) hx, rfl⟩
  obtain ⟨D, hD, hDc⟩ := Nat.sInf_mem hne
  rw [domNum, ← hDc]
  exact dom_lower D hD
