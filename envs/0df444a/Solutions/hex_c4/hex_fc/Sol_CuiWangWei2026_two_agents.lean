-- Prove2me | solution 1 for CuiWangWei2026.two_agents
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:04:29.883239+00:00
-- url     : https://prove2.me/submissions/27b6c83c-5ea3-4561-9556-50360f11007d

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (m : ℕ) (v : Valuations 2 m) (hv : IsMonotoneVal v) (hnn : IsNonnegVal v) :
    HasCompleteEFX v := by
  classical
  let f : Finset (Fin m) → ℝ := fun S => min (v 0 S) (v 0 Sᶜ)
  obtain ⟨S0, -, hS0⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin m))) f
    ⟨∅, Finset.mem_univ _⟩
  have hmax : ∀ S', f S' ≤ f S0 := fun S' => hS0 S' (Finset.mem_univ _)
  let cand := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => f S = f S0)
  let P' : Finset (Fin m) → Finset (Fin m) := fun S => if v 0 S ≤ v 0 Sᶜ then S else Sᶜ
  obtain ⟨S, hSc, hS⟩ := Finset.exists_max_image cand (fun S => (P' S).card)
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfS : f S = f S0 := (Finset.mem_filter.mp hSc).2
  have hPm : v 0 (P' S) = f S0 ∧ v 0 (P' S) ≤ v 0 (P' S)ᶜ := by
    simp only [P']
    split_ifs with h
    · exact ⟨by rw [← hfS]; simp only [f]; rw [min_eq_left h], h⟩
    · push_neg at h
      rw [compl_compl]
      exact ⟨by rw [← hfS]; simp only [f]; rw [min_eq_right h.le], h.le⟩
  have efxQ : ∀ g ∈ (P' S)ᶜ, v 0 ((P' S)ᶜ.erase g) ≤ v 0 (P' S) := by
    intro g hg
    by_contra hlt
    push_neg at hlt
    have hgP : g ∉ P' S := by simpa using hg
    have hS'c : (insert g (P' S))ᶜ = (P' S)ᶜ.erase g := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or] <;> tauto
    have h1 : v 0 (P' S) ≤ v 0 (insert g (P' S)) := hv 0 (Finset.subset_insert _ _)
    have hfS' : f (insert g (P' S)) = f S0 := by
      apply le_antisymm (hmax _)
      show f S0 ≤ min (v 0 (insert g (P' S))) (v 0 (insert g (P' S))ᶜ)
      rw [hS'c, ← hPm.1]
      exact le_min h1 hlt.le
    have hvS' : v 0 (insert g (P' S)) = f S0 := by
      simp only [f] at hfS'; rw [hS'c] at hfS'
      rcases min_choice (v 0 (insert g (P' S))) (v 0 ((P' S)ᶜ.erase g)) with h | h
      · rw [h] at hfS'; exact hfS'
      · rw [h] at hfS'; rw [hPm.1] at hlt; linarith
    have hP'S' : P' (insert g (P' S)) = insert g (P' S) := by
      simp only [P']; rw [if_pos]; rw [hS'c, hvS']; rw [hPm.1] at hlt; exact hlt.le
    have := hS (insert g (P' S)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfS'⟩)
    rw [hP'S', Finset.card_insert_of_notMem hgP] at this
    omega
  set P := P' S with hP
  by_cases h1 : v 1 P ≤ v 1 Pᶜ
  · refine ⟨![P, Pᶜ], ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hab
    · intro g
      by_cases hg : g ∈ P
      · exact ⟨0, by simpa using hg⟩
      · exact ⟨1, by simpa using hg⟩
    · intro i j g hg
      fin_cases i <;> fin_cases j
      · exact hv 0 (Finset.erase_subset _ _)
      · exact efxQ g (by simpa using hg)
      · exact (hv 1 (Finset.erase_subset _ _)).trans h1
      · exact hv 1 (Finset.erase_subset _ _)
  · push_neg at h1
    refine ⟨![Pᶜ, P], ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact absurd rfl hab
    · intro g
      by_cases hg : g ∈ P
      · exact ⟨1, by simpa using hg⟩
      · exact ⟨0, by simpa using hg⟩
    · intro i j g hg
      fin_cases i <;> fin_cases j
      · exact hv 0 (Finset.erase_subset _ _)
      · exact (hv 0 (Finset.erase_subset _ _)).trans hPm.2
      · exact (hv 1 (Finset.erase_subset _ _)).trans h1.le
      · exact hv 1 (Finset.erase_subset _ _)


