-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.rooted_min_cut_extremal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:26.63292+00:00
-- url     : https://prove2.me/submissions/d3cb0c1e-52da-4487-a7ef-5395c03368dd

import Mathlib
import Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (v : Fin n) (hex : ∃ S, IsRootedMinimum G w r S ∧ v ∈ S) :
    ∃ S₀ S₁, IsRootedMinimum G w r S₀ ∧ v ∈ S₀ ∧ IsRootedMinimum G w r S₁ ∧ v ∈ S₁ ∧
      ∀ S, IsRootedMinimum G w r S → v ∈ S → S₀ ⊆ S ∧ S ⊆ S₁ := by
  set C := Finset.univ.filter
    (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧ v ∈ S) with hC
  let P : Finset (Fin n) → Prop := fun X => X = Finset.univ ∨ (IsRootedMinimum G w r X ∧ v ∈ X)
  let Q : Finset (Fin n) → Prop := fun X => X = ∅ ∨ (IsRootedMinimum G w r X ∧ v ∈ X)
  have hP : P (C.inf id) := by
    apply Finset.inf_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2, hb.2⟩
      exact ⟨(rooted_min_cuts_lattice G r w hw a b ha.1 hb.1 ⟨v, hv⟩).1, hv⟩
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  have hQ : Q (C.sup id) := by
    apply Finset.sup_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2, hb.2⟩
      exact ⟨(rooted_min_cuts_lattice G r w hw a b ha.1 hb.1 ⟨v, hv⟩).2,
        Finset.mem_union.2 (Or.inl ha.2)⟩
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  obtain ⟨S, hS1, hS2⟩ := hex
  have hSC : S ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS1, hS2⟩
  have hle : C.inf id ⊆ S := Finset.inf_le (f := id) hSC
  have hge : S ⊆ C.sup id := Finset.le_sup (f := id) hSC
  have hP' : IsRootedMinimum G w r (C.inf id) ∧ v ∈ C.inf id := by
    rcases hP with hP | hP
    · exfalso; rw [hP] at hle; exact hS1.1.2 (hle (Finset.mem_univ r))
    · exact hP
  have hQ' : IsRootedMinimum G w r (C.sup id) ∧ v ∈ C.sup id := by
    rcases hQ with hQ | hQ
    · exfalso; rw [hQ] at hge; exact absurd (hge hS2) (Finset.notMem_empty v)
    · exact hQ
  refine ⟨C.inf id, C.sup id, hP'.1, hP'.2, hQ'.1, hQ'.2, fun S' h1 h2 => ?_⟩
  have hS'C : S' ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
  exact ⟨Finset.inf_le (f := id) hS'C, Finset.le_sup (f := id) hS'C⟩
