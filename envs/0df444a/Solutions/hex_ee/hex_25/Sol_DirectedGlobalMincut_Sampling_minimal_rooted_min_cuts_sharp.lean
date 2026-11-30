-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.minimal_rooted_min_cuts_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:47:50.504582+00:00
-- url     : https://prove2.me/submissions/e59d213d-b8de-47f9-a30a-36f5ee6a4a4b

import Mathlib
import Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

theorem solution (k : ℕ) :
    ∃ G : Graph (k + 1) k,
      (Finset.univ.filter (fun S : Finset (Fin (k + 1)) =>
        IsRootedMinimum G (fun _ => 1) 0 S ∧
        ∀ S', IsRootedMinimum G (fun _ => 1) 0 S' → S' ⊆ S → S' = S)).card = k := by
  let G : Graph (k + 1) k := ⟨fun _ => 0, fun i => i.succ, Finset.univ⟩
  refine ⟨G, le_antisymm ?_ ?_⟩
  · have := (minimal_rooted_min_cuts_disjoint G 0 (fun _ => 1) (fun _ => zero_le_one)).2
    simpa using this
  · -- weight lower bound
    have hlow : ∀ U, IsRootedCut (0 : Fin (k + 1)) U → (1 : ℝ) ≤ cutWeight G (fun _ => 1) U := by
      intro U hU
      obtain ⟨u, hu⟩ := hU.1
      have hu0 : u ≠ 0 := fun h => hU.2 (h ▸ hu)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hu0
      have hj : j ∈ G.enteringArcs U := by
        simp only [Digraph.enteringArcs, G, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hU.2, hu⟩
      unfold cutWeight
      calc (1 : ℝ) = ∑ e ∈ ({j} : Finset (Fin k)), (fun _ => (1 : ℝ)) e := by simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.2 hj)
            (fun _ _ _ => zero_le_one)
    have hsing : ∀ j : Fin k, cutWeight G (fun _ => 1) {j.succ} = 1 := by
      intro j
      have : G.enteringArcs {j.succ} = {j} := by
        ext i
        simp only [Digraph.enteringArcs, G, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.succ_inj]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro rfl; exact ⟨(Fin.succ_ne_zero _).symm, rfl⟩
      unfold cutWeight; rw [this]; simp
    have hmem : ∀ j : Fin k, ({j.succ} : Finset (Fin (k + 1))) ∈ Finset.univ.filter
        (fun S : Finset (Fin (k + 1)) => IsRootedMinimum G (fun _ => 1) 0 S ∧
          ∀ S', IsRootedMinimum G (fun _ => 1) 0 S' → S' ⊆ S → S' = S) := by
      intro j
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨Finset.singleton_nonempty _, ?_⟩,
        fun U hU => (hsing j).le.trans (hlow U hU)⟩, fun S' hS' hsub => ?_⟩
      · simp [(Fin.succ_ne_zero j).symm]
      · exact Finset.Subset.antisymm hsub
          (Finset.singleton_subset_iff.2 (by
            obtain ⟨v, hv⟩ := hS'.1.1
            have := hsub hv
            rw [Finset.mem_singleton] at this
            exact this ▸ hv))
    have := Finset.card_le_card_of_injOn (fun j : Fin k => ({j.succ} : Finset (Fin (k + 1))))
      (s := Finset.univ) (fun j _ => hmem j) (by
        intro a _ b _ h
        simpa using h)
    simpa using this
