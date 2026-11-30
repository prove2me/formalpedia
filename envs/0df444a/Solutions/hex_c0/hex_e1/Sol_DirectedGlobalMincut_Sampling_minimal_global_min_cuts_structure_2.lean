-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.minimal_global_min_cuts_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:09.725855+00:00
-- url     : https://prove2.me/submissions/f4a388d6-0bd8-4364-b71d-8ec9fa70291c

import Mathlib
import Theorems.hex_4d.hex_33.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_uncross

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧
      ∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ) ∧
    ∀ v : Fin n, (M.filter (fun S => v ∉ S)).card ≤ n - 1 := by
  intro M
  have hcov : ∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ := by
    intro S₁ h1 S₂ h2 hne hI
    obtain ⟨m1, min1⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨m2, min2⟩ := (Finset.mem_filter.1 h2).2
    by_contra hU
    have hmin := (global_min_cuts_uncross G w hw S₁ S₂ m1 m2 hI hU).1
    have e1 := min1 _ hmin Finset.inter_subset_left
    have e2 := min2 _ hmin Finset.inter_subset_right
    exact hne (e1.symm.trans e2)
  refine ⟨hcov, fun v => ?_⟩
  set N := M.filter (fun S => v ∉ S) with hN
  have hdisj : ∀ S₁ ∈ N, ∀ S₂ ∈ N, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ h1 S₂ h2 hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hI
    have hIne : (S₁ ∩ S₂).Nonempty := Finset.nonempty_iff_ne_empty.2 hI
    have hU := hcov S₁ (Finset.mem_filter.1 h1).1 S₂ (Finset.mem_filter.1 h2).1 hne hIne
    have hv : v ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_univ v
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_filter.1 h1).2 h
    · exact (Finset.mem_filter.1 h2).2 h
  have hpd : (N : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb hab
    exact hdisj a ha b hb hab
  have hcard : (N.biUnion id).card = ∑ S ∈ N, S.card := Finset.card_biUnion hpd
  have hsub : N.biUnion id ⊆ Finset.univ.erase v := by
    intro u hu
    obtain ⟨S, hS, huS⟩ := Finset.mem_biUnion.1 hu
    have := (Finset.mem_filter.1 hS).2
    exact Finset.mem_erase.2 ⟨fun h => this (h ▸ huS), Finset.mem_univ _⟩
  have h1 : N.card ≤ ∑ S ∈ N, S.card := by
    calc N.card = ∑ S ∈ N, 1 := by simp
      _ ≤ ∑ S ∈ N, S.card := Finset.sum_le_sum fun S hS =>
          Finset.card_pos.2 (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1.1.1
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega
