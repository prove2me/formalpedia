-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_tree_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:01.616369+00:00
-- url     : https://prove2.me/submissions/b8eec014-0663-4dff-85fd-5343c2d4d7d4

import Mathlib
import Theorems.hex_27.hex_75.Thm_DirectedGlobalMincut_Sampling_real_weight_tree_sampling

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k₁ : ℕ) (c₁ : Fin k₁ → ℝ) (U₁ : Fin k₁ → Finset (Fin m))
      (k₂ : ℕ) (c₂ : Fin k₂ → ℝ) (U₂ : Fin k₂ → Finset (Fin m)),
      (∀ i, 0 ≤ c₁ i) ∧ ∑ i, c₁ i = 1 ∧ (∀ i, IsTree G r (U₁ i)) ∧
      (∀ i, 0 ≤ c₂ i) ∧ ∑ i, c₂ i = 1 ∧ (∀ i, IsTree (reverseGraph G) r (U₂ i)) ∧
      ∀ S, IsCut S →
        (r ∉ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c₁ i * (if OneRespects G (U₁ i) S then 1 else 0)) ∧
        (r ∈ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c₂ i * (if OneRespects (reverseGraph G) (U₂ i) (Finset.univ \ S) then 1 else 0)) := by
  have hrev : ∀ S : Finset (Fin n), (reverseGraph G).enteringArcs (Finset.univ \ S) =
      G.enteringArcs S := by
    intro S; ext a
    simp [Digraph.enteringArcs, reverseGraph, and_comm]
  have hcut1 : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e :=
    fun S hS => hcut S ⟨hS.1, fun hu => hS.2 (hu ▸ Finset.mem_univ r)⟩
  have hcut2 : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ (reverseGraph G).enteringArcs S, w e := by
    intro S hS
    have hS' : Finset.univ \ (Finset.univ \ S) = S := by simp
    have hc : IsCut (Finset.univ \ S) := by
      refine ⟨⟨r, by simp [hS.2]⟩, fun hu => ?_⟩
      obtain ⟨v, hv⟩ := hS.1
      have : v ∈ Finset.univ \ S := by rw [hu]; exact Finset.mem_univ v
      simp [hv] at this
    have := hcut _ hc
    rw [← hrev, hS'] at this; exact this
  obtain ⟨k₁, c₁, U₁, h10, h11, h1T, -, h1R⟩ :=
    real_weight_tree_sampling G r w hw lam hlam hcut1 L hL0 hL
  obtain ⟨k₂, c₂, U₂, h20, h21, h2T, -, h2R⟩ :=
    real_weight_tree_sampling (reverseGraph G) r w hw lam hlam hcut2 L hL0 hL
  refine ⟨k₁, c₁, U₁, k₂, c₂, U₂, h10, h11, h1T, h20, h21, h2T, fun S hS => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · exact h1R S ⟨hS.1, hr⟩
  · have hc : IsRootedCut r (Finset.univ \ S) := by
      refine ⟨?_, by simp [hr]⟩
      rw [Finset.nonempty_iff_ne_empty]; intro h
      apply hS.2; rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x))
    have := h2R _ hc
    rwa [hrev] at this
