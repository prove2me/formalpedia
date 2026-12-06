-- Prove2me | solution 1 for PrecDTree.Main.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:26:07.11021+00:00
-- url     : https://prove2.me/submissions/168273ed-0e00-4bf7-a488-3982286a6013

import Mathlib
import Definitions.hex_b5.hex_b1.Def_PrecDTree_Main_Xi

set_option autoImplicit false

namespace PrecDTree.Main

namespace L34

variable {m : ℕ} {H : Type} [DecidableEq H]

theorem not_mem_U (T : Fin m → H → ℕ) (Hs : Finset H) (h : H) (hh : h ∈ Hs)
    (hn : h ∉ Uxi T Hs) (t : Fin m) : 3 * Hs.card < 4 * (block T Hs t (T t h)).card := by
  by_contra hc
  push Not at hc
  apply hn
  unfold Uxi coverUniverse
  rw [Finset.mem_biUnion]
  refine ⟨t, Finset.mem_univ _, ?_⟩
  unfold xi
  rw [Finset.mem_filter]
  exact ⟨hh, hc⟩

theorem out_unique (T : Fin m → H → ℕ) (Hs : Finset H) (hid : Identifiable T Hs)
    (h₁ h₂ : H) (h₁m : h₁ ∈ Hs) (h₂m : h₂ ∈ Hs) (h₁n : h₁ ∉ Uxi T Hs) (h₂n : h₂ ∉ Uxi T Hs) :
    h₁ = h₂ := by
  by_contra hne
  obtain ⟨t, ht⟩ := hid h₁ h₁m h₂ h₂m hne
  have a := not_mem_U T Hs h₁ h₁m h₁n t
  have b := not_mem_U T Hs h₂ h₂m h₂n t
  have hdisj : Disjoint (block T Hs t (T t h₁)) (block T Hs t (T t h₂)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [block, Finset.mem_filter] at hx1 hx2
    exact ht (hx1.2.symm.trans hx2.2)
  have hsub : block T Hs t (T t h₁) ∪ block T Hs t (T t h₂) ⊆ Hs :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

theorem main (T : Fin m → H → ℕ) (Hs : Finset H) (hid : Identifiable T Hs)
    (hn : 2 ≤ Hs.card) :
    (Hs.card : ℝ) - 1 ≤ ((Uxi T Hs).card : ℝ) ∧
      (4 : ℝ) / 5 * (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) := by
  have hout : (Hs \ Uxi T Hs).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_sdiff] at ha hb
    exact out_unique T Hs hid a b ha.1 hb.1 ha.2 hb.2
  have hin : (Hs ∩ Uxi T Hs).card ≤ (Uxi T Hs).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hsplit := Finset.card_sdiff_add_card_inter Hs (Uxi T Hs)
  have h1 : Hs.card ≤ (Uxi T Hs).card + 1 := by omega
  have h1r : (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) + 1 := by exact_mod_cast h1
  refine ⟨by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos (Hs \ Uxi T Hs).card with h0 | hpos
  · have : Hs.card ≤ (Uxi T Hs).card := by omega
    have : (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) ≤ Hs.card := by positivity
    linarith
  · obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_sdiff] at hh
    -- some other hypothesis
    obtain ⟨h', hh', hne⟩ : ∃ h' ∈ Hs, h' ≠ h := by
      by_contra hc
      push Not at hc
      have : Hs ⊆ {h} := fun x hx => Finset.mem_singleton.2 (hc x hx)
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨t, ht⟩ := hid h' hh' h hh.1 hne
    have a := not_mem_U T Hs h hh.1 hh.2 t
    have hsub : block T Hs t (T t h) ⊆ Hs.erase h' := by
      intro x hx
      simp only [block, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨?_, hx.1⟩
      rintro rfl
      exact ht hx.2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hh'] at this
    have h5 : 5 ≤ Hs.card := by omega
    have h5r : (5 : ℝ) ≤ Hs.card := by exact_mod_cast h5
    linarith

end L34

end PrecDTree.Main

open PrecDTree.Main in
theorem solution {m : ℕ} {H : Type} [DecidableEq H] (T : Fin m → H → ℕ) (Hs : Finset H)
    (hid : Identifiable T Hs) (hn : 2 ≤ Hs.card) :
    (Hs.card : ℝ) - 1 ≤ ((Uxi T Hs).card : ℝ) ∧
      (4 : ℝ) / 5 * (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) :=
  L34.main T Hs hid hn

#print axioms solution
