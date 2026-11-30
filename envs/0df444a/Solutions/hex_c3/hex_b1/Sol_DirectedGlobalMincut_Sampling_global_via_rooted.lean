-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_via_rooted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:13:39.482876+00:00
-- url     : https://prove2.me/submissions/b75d600e-ea58-44ce-b1dc-5e1dfd162d81

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace GR

variable {n m : ℕ}

lemma rev_entering (G : Graph n m) (S : Finset (Fin n)) :
    (reverseGraph G).enteringArcs S = G.enteringArcs (Finset.univ \ S) := by
  ext e
  simp [Digraph.enteringArcs, reverseGraph, and_comm]

lemma rev_weight (G : Graph n m) (w : Fin m → ℝ) (S : Finset (Fin n)) :
    cutWeight (reverseGraph G) w S = cutWeight G w (Finset.univ \ S) := by
  unfold cutWeight; rw [rev_entering]

lemma compl_compl' (S : Finset (Fin n)) : Finset.univ \ (Finset.univ \ S) = S := by
  ext x; simp

theorem gvr (G : Graph n m) (w : Fin m → ℝ) (r : Fin n)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsRootedMinimum G w r S₁)
    (h₂ : IsRootedMinimum (reverseGraph G) w r S₂) :
    IsMinimumCut G w
      (if cutWeight G w S₁ ≤ cutWeight (reverseGraph G) w S₂ then S₁ else Finset.univ \ S₂) := by
  have hc1 : IsCut S₁ := ⟨h₁.1.1, fun h => h₁.1.2 (h ▸ Finset.mem_univ r)⟩
  have hc2 : IsCut (Finset.univ \ S₂) := by
    refine ⟨⟨r, by simp [h₂.1.2]⟩, fun h => ?_⟩
    obtain ⟨x, hx⟩ := h₂.1.1
    have : x ∈ Finset.univ \ S₂ := by rw [h]; exact Finset.mem_univ x
    simp [hx] at this
  have key : ∀ U, IsCut U →
      min (cutWeight G w S₁) (cutWeight (reverseGraph G) w S₂) ≤ cutWeight G w U := by
    intro U hU
    by_cases hr : r ∈ U
    · have hU' : IsRootedCut r (Finset.univ \ U) := by
        refine ⟨?_, by simp [hr]⟩
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        exact hU.2 (Finset.eq_univ_of_forall (fun x => hne (Finset.mem_univ x)))
      have := h₂.2 _ hU'
      rw [rev_weight G w (Finset.univ \ U), compl_compl'] at this
      exact (min_le_right _ _).trans this
    · exact (min_le_left _ _).trans (h₁.2 U ⟨hU.1, hr⟩)
  split_ifs with h
  · refine ⟨hc1, fun U hU => ?_⟩
    have := key U hU
    rwa [min_eq_left h] at this
  · refine ⟨hc2, fun U hU => ?_⟩
    have := key U hU
    rw [min_eq_right (le_of_lt (not_le.mp h)), rev_weight] at this
    exact this

end GR

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (r : Fin n)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsRootedMinimum G w r S₁)
    (h₂ : IsRootedMinimum (reverseGraph G) w r S₂) :
    IsMinimumCut G w
      (if cutWeight G w S₁ ≤ cutWeight (reverseGraph G) w S₂ then S₁ else Finset.univ \ S₂) :=
  GR.gvr G w r S₁ S₂ h₁ h₂
