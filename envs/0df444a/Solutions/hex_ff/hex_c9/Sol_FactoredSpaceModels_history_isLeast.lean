-- Prove2me | solution 1 for FactoredSpaceModels.history_isLeast
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:13:20.721645+00:00
-- url     : https://prove2.me/submissions/fa767f22-0e81-4822-ae15-268bc7d57c9a

import Mathlib.Data.Finset.Lattice.Fold
import Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core

open Finset FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}

omit [Fintype I] in
private theorem merge_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∈ J) :
    merge J ω₁ ω₂ i = ω₁ i := by simp [merge, hi]

omit [Fintype I] in
private theorem merge_not_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∉ J) :
    merge J ω₁ ω₂ i = ω₂ i := by simp [merge, hi]
private theorem merge_univ (ω₁ ω₂ : Ω) : merge Finset.univ ω₁ ω₂ = ω₁ := by ext i; simp [merge]
private theorem disintegrates_univ (C : Set Ω) : Disintegrates Finset.univ C :=
  fun ω₁ ω₂ h₁ _ => by rw [merge_univ]; exact h₁
omit [Fintype I] in
/-- Disintegration is closed under intersection (Lemma A.1). -/
private theorem disintegrates_inter (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∩ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ ω₁ ω₂ h₁ h₂
  have key : merge (J ∩ K) ω₁ ω₂ = merge K (merge J ω₁ ω₂) ω₂ := by
    ext i
    by_cases hk : i ∈ K
    · by_cases hj : i ∈ J
      · rw [merge_mem _ _ _ (Finset.mem_inter.mpr ⟨hj, hk⟩),
             merge_mem K _ _ hk, merge_mem J _ _ hj]
      · have hjk : i ∉ J ∩ K := fun h => hj (Finset.mem_inter.mp h).1
        rw [merge_not_mem _ _ _ hjk, merge_mem K _ _ hk, merge_not_mem J _ _ hj]
    · have hjk : i ∉ J ∩ K := fun h => hk (Finset.mem_inter.mp h).2
      rw [merge_not_mem _ _ _ hjk, merge_not_mem K _ _ hk]
  rw [key]; exact hK _ _ h₃ h₂
private theorem generates_univ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates Finset.univ X C :=
  ⟨disintegrates_univ C, fun _ω₁ _ω₂ _ _ h =>
    congr_arg X (funext fun i => h i (mem_univ i))⟩

omit [Fintype I] in
/-- Generation is closed under intersection (Lemma A.2). -/
private theorem generates_inter {α : Type*} (J K : Finset I) (X : Ω → α)
    (C : Set Ω) (hJ : Generates J X C) (hK : Generates K X C) :
    Generates (J ∩ K) X C := by
  refine ⟨disintegrates_inter J K C hJ.1 hK.1, fun ω₁ ω₂ h₁ h₂ hJK => ?_⟩
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ.1 ω₁ ω₂ h₁ h₂
  exact (hJ.2 ω₁ _ h₁ h₃ fun i hi => (merge_mem J ω₁ ω₂ hi).symm).trans
    (hK.2 _ ω₂ h₃ h₂ fun i hi => by
      by_cases hj : i ∈ J
      · exact (merge_mem J ω₁ ω₂ hj).trans (hJK i (mem_inter.mpr ⟨hj, hi⟩))
      · exact merge_not_mem J ω₁ ω₂ hj)

private theorem mem_history_iff {α : Type*} (X : Ω → α)
    (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∀ J : Finset I, Generates J X C → i ∈ J := by simp [ℋ]

private theorem history_minimal {α : Type*} (X : Ω → α)
    (C : Set Ω) (J : Finset I) (hJ : Generates J X C) : ℋ X C ⊆ J :=
  fun i hi => (mem_history_iff X C i).mp hi J hJ

private lemma generates_fin_inf {α : Type*} (X : Ω → α)
    (C : Set Ω) (s : Finset (Finset I))
    (h : ∀ J ∈ s, Generates J X C) : Generates (s.inf id) X C := by
  induction s using Finset.induction with
  | empty => simpa [Finset.inf_empty] using generates_univ X C
  | @insert a t _ ih =>
    rw [Finset.inf_insert]; simp only [id]
    exact generates_inter a (t.inf id) X C
      (h a (Finset.mem_insert_self a t))
      (ih fun J hJ => h J (Finset.mem_insert.mpr (Or.inr hJ)))

/-- `ℋ X C` generates X given C (Lemma 4.8). -/
private theorem history_generates {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates (ℋ X C) X C := by
  classical
  let gens : Finset (Finset I) := Finset.univ.filter (fun J => Generates J X C)
  have hℋ : ℋ X C = gens.inf id := by
    ext i
    rw [mem_history_iff]
    rw [← Finset.singleton_subset_iff, Finset.le_inf_iff]
    simp [gens, Finset.singleton_subset_iff]
  rw [hℋ]
  exact generates_fin_inf X C gens fun J hJ => (Finset.mem_filter.mp hJ).2

/-- The history is the unique least generating set, as in the paper. -/
theorem solution {α : Type*} (X : Ω → α)
    (C : Set Ω) :
    IsLeast {J : Finset I | Generates J X C} (ℋ X C) :=
  ⟨history_generates X C, fun J hJ => history_minimal X C J hJ⟩
