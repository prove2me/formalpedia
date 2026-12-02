-- Prove2me | solution 1 for MultiCorrectPAC.Demo.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:29:20.880392+00:00
-- url     : https://prove2.me/submissions/c4cc6f17-3ddd-464b-8433-3d63651d10df

import Mathlib
import Definitions.hex_25.hex_3b.Def_MultiCorrectPAC_Demo_Hypotheses
import Definitions.hex_37.hex_a3.Def_MultiCorrectPAC_Demo_Dimensions

section
open scoped ENNReal

namespace MultiCorrectPAC.Demo

namespace Dev.L8

theorem part1 (ℓ : ℕ) {Y : Type*} [Nonempty Y] (𝒜 : Set (Finset Y)) (hA : ∀ A ∈ 𝒜, InA ℓ A)
    (hE : EmptyInter 𝒜) :
    ∃ 𝒜' : Finset (Finset Y), (↑𝒜' : Set (Finset Y)) ⊆ 𝒜 ∧ 𝒜'.card ≤ ℓ + 1 ∧
        EmptyInter (↑𝒜' : Set (Finset Y)) := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty Y›
  obtain ⟨A0, hA0, -⟩ := hE y0
  choose g hg1 hg2 using hE
  refine ⟨insert A0 (A0.image g), ?_, ?_, ?_⟩
  · intro B hB
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hB
    rcases hB with rfl | ⟨y, -, rfl⟩
    · exact hA0
    · exact hg1 y
  · have h1 := Finset.card_insert_le A0 (A0.image g)
    have h2 := Finset.card_image_le (s := A0) (f := g)
    have h3 := (hA A0 hA0).2
    omega
  · intro y
    by_cases hy : y ∈ A0
    · exact ⟨g y, by simp [Finset.mem_image]; exact Or.inr ⟨y, hy, rfl⟩, hg2 y⟩
    · exact ⟨A0, by simp, hy⟩

theorem part2 (ℓ : ℕ) {Y : Type*} [Nonempty Y] (𝒜 : Finset (Finset Y))
    (hA : ∀ A ∈ 𝒜, InA ℓ A) (hm : IsMinimalEmptyInter 𝒜) :
    2 ≤ 𝒜.card ∧ 𝒜.card ≤ ℓ + 1 := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty Y›
  obtain ⟨hE, hmin⟩ := hm
  constructor
  · by_contra hlt
    push_neg at hlt
    interval_cases hc : 𝒜.card
    · obtain ⟨A, hA', -⟩ := hE y0
      have : 𝒜.Nonempty := ⟨A, hA'⟩
      rw [Finset.card_eq_zero] at hc
      simp [hc] at this
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨y, hy⟩ := (hA A (by simp)).1
      obtain ⟨B, hB, hyB⟩ := hE y
      simp at hB; subst hB; exact hyB hy
  · obtain ⟨𝒜', hsub, hcard, hE'⟩ := part1 ℓ (𝒜 : Set (Finset Y))
      (fun A hA' => hA A hA') hE
    have : 𝒜' = 𝒜 := by
      by_contra hne
      exact hmin 𝒜' (Finset.ssubset_iff_subset_ne.mpr ⟨by exact_mod_cast hsub, hne⟩) hE'
    rw [← this]; exact hcard

end Dev.L8

theorem chk_lemma_8 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {Y : Type*} [Nonempty Y] :
    (∀ 𝒜 : Set (Finset Y), (∀ A ∈ 𝒜, InA ℓ A) → EmptyInter 𝒜 →
      ∃ 𝒜' : Finset (Finset Y), (↑𝒜' : Set (Finset Y)) ⊆ 𝒜 ∧ 𝒜'.card ≤ ℓ + 1 ∧
        EmptyInter (↑𝒜' : Set (Finset Y))) ∧
    (∀ 𝒜 : Finset (Finset Y), (∀ A ∈ 𝒜, InA ℓ A) → IsMinimalEmptyInter 𝒜 →
      2 ≤ 𝒜.card ∧ 𝒜.card ≤ ℓ + 1) :=
  ⟨fun 𝒜 hA hE => Dev.L8.part1 ℓ 𝒜 hA hE, fun 𝒜 hA hm => Dev.L8.part2 ℓ 𝒜 hA hm⟩

end MultiCorrectPAC.Demo
end

theorem solution : type_of% @MultiCorrectPAC.Demo.chk_lemma_8 := @MultiCorrectPAC.Demo.chk_lemma_8
