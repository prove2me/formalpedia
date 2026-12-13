-- Prove2me | solution 1 for ElliottHalberstam.sum_ne_one_le_sum_divisors
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.860567+00:00
-- url     : https://prove2.me/submissions/d177f0be-08e0-4166-b50a-a27c5e873bef

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

section
open Finset

namespace ElliottHalberstam

theorem changeLevel_congr {d₁ d₂ q : ℕ} (h : d₁ = d₂) (ψ₁ : DirichletCharacter ℂ d₁)
    (ψ₂ : DirichletCharacter ℂ d₂) (hψ : HEq ψ₁ ψ₂) (h₁ : d₁ ∣ q) (h₂ : d₂ ∣ q) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  subst h
  rw [eq_of_heq hψ]

/-- A character mod `q` is determined by its conductor and its primitive character. -/
theorem primitivePair_injective (q : ℕ) :
    Function.Injective (primitivePair : DirichletCharacter ℂ q → CharPair) := by
  intro χ₁ χ₂ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  rw [← χ₁.changeLevel_primitiveCharacter, ← χ₂.changeLevel_primitiveCharacter]
  exact changeLevel_congr h1 _ _ h2 _ _

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (G : CharPair → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), G (primitivePair χ) ≤
      ∑ d ∈ q.divisors with 2 ≤ d,
        ∑ χ' : DirichletCharacter ℂ d with χ'.IsPrimitive, G ⟨d, χ'⟩ := by
  rw [← sum_sigma (q.divisors.filter (2 ≤ ·))
    (fun d ↦ (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)) G,
    ← sum_image (f := G) (g := primitivePair) fun χ₁ _ χ₂ _ h ↦ primitivePair_injective q h]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hG s
  obtain ⟨χ, hχ, rfl⟩ := mem_image.1 hs
  have hne : χ ≠ 1 := (mem_erase.1 hχ).1
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have h1 : χ.conductor ≠ 1 := fun h ↦ hne (χ.eq_one_iff_conductor_eq_one.2 h)
  have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  rw [mem_sigma, mem_filter, mem_filter, Nat.mem_divisors]
  exact ⟨⟨⟨hdvd, NeZero.ne q⟩, by change 2 ≤ χ.conductor; omega⟩, mem_univ _,
    χ.primitiveCharacter_isPrimitive⟩
