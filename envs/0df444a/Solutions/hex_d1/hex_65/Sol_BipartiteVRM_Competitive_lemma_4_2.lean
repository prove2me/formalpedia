-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:19:58.509027+00:00
-- url     : https://prove2.me/submissions/e528ca68-6d7a-4071-a764-d7e7d36accd8

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace OFF42

theorem not_last_of_mem_dropLast {α : Type*} (l : List α) (x v : α) (hnd : l.Nodup)
    (hl : l.getLast? = some x) (hv : v ∈ l.dropLast) : v ≠ x := by
  have hne : l ≠ [] := by intro h; simp [h] at hl
  have hx : l.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
  have hsplit := List.dropLast_append_getLast hne
  rw [hx] at hsplit
  rw [← hsplit] at hnd
  rintro rfl
  have := (List.nodup_append.1 hnd).2.2
  exact this v hv v (by simp) rfl

theorem saturated_mem {M : Matching} {v : Vertex} (h : saturated M v) :
    ∃ e ∈ M, v = Sum.inl e.1 ∨ v = Sum.inr e.2 := by
  cases v with
  | inl r =>
    simp only [saturated, Finset.mem_image] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨e, he, Or.inl rfl⟩
  | inr s =>
    simp only [saturated, Finset.mem_image] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨e, he, Or.inr rfl⟩

end OFF42

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (Mstar : Matching)
    (hMstar : IsOptimal I Mstar) (t : ℝ) (ht : 0 ≤ t) :
    (∀ r ∈ freeAt I γ tie t, ∀ p ∈ freeAt I γ tie t, r ≠ p →
      Disjoint (pathEdges (optimalPath I γ tie Mstar t r))
        (pathEdges (optimalPath I γ tie Mstar t p))) ∧
    (∀ r ∈ freeAt I γ tie t, ∀ v ∈ (optimalPath I γ tie Mstar t r).dropLast.tail,
      I.arrival v ≤ t) := by
  classical
  obtain ⟨_, h2, h3, h4, _, _⟩ := Proof.stable_facts I γ hγ tie t ht
  have hfree : ∀ r ∈ freeAt I γ tie t, r ∈ I.requests ∧ I.arrival (.inl r) ≤ t ∧
      ¬ saturated (stateAt I γ tie t).off (.inl r) := by
    intro r hr
    unfold freeAt at hr
    rw [Finset.mem_filter] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2⟩
  have W := fun r (hr : r ∈ freeAt I γ tie t) =>
    Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar h3 hMstar.1.1
      hMstar.1.2.1 hMstar.1.2.2 r (hfree r hr).1 (hfree r hr).2.2
  have hsize : I.size = I.requests.card := rfl
  refine ⟨?_, ?_⟩
  · intro r hr p hp hrp
    have := (W r hr).2.2.2.2.2.2.2.2 p (hfree p hp).1 (hfree p hp).2.2 (Ne.symm hrp)
    simpa [optimalPath, hsize] using this
  · intro r hr v hv
    obtain ⟨hnd, _, _, ⟨s, hlast, _, _, _, hcls, _⟩, _⟩ := W r hr
    have hv' : v ∈ (optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r).dropLast.tail := by
      simpa [optimalPath, hsize] using hv
    have hvd := List.mem_of_mem_tail hv'
    have hvP := List.mem_of_mem_dropLast hvd
    have hne := OFF42.not_last_of_mem_dropLast _ _ _ hnd hlast hvd
    rcases hcls v hvP with rfl | rfl | hsat
    · exact (hfree r hr).2.1
    · exact absurd rfl hne
    · obtain ⟨e, he, hve⟩ := OFF42.saturated_mem hsat
      rcases hve with rfl | rfl
      · exact (h2 _ (h4 e he).1).2
      · exact (h2 _ (h4 e he).2).2
