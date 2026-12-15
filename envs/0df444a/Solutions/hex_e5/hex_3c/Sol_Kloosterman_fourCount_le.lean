-- Prove2me | solution 1 for Kloosterman.fourCount_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:01.480158+00:00
-- url     : https://prove2.me/submissions/4b42f1a4-4ad0-47d1-950a-4f23f3ec4aea

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]
theorem solution : fourCount p ≤ 3 * (p - 1) ^ 2 := by
  classical
  set U := (ZMod p)ˣ
  have hU : Fintype.card (U × U) = (p - 1) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, sq]
  set g₁ : U × U → (U × U) × (U × U) := fun s ↦ (s, s)
  set g₂ : U × U → (U × U) × (U × U) := fun s ↦ (s, (s.2, s.1))
  set g₃ : U × U → (U × U) × (U × U) := fun s ↦ ((s.1, -s.1), (s.2, -s.2))
  have hsub : (univ.filter fun st : (U × U) × (U × U) ↦
      (st.1.1 : ZMod p) + (st.1.2 : ZMod p) = (st.2.1 : ZMod p) + (st.2.2 : ZMod p) ∧
      ((st.1.1⁻¹ : U) : ZMod p) + ((st.1.2⁻¹ : U) : ZMod p) =
        ((st.2.1⁻¹ : U) : ZMod p) + ((st.2.2⁻¹ : U) : ZMod p)) ⊆
      univ.image g₁ ∪ univ.image g₂ ∪ univ.image g₃ := by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hst
    obtain ⟨h1, h2⟩ := (mem_filter.1 hst).2
    simp only at h1 h2
    have e1 : ((x₁⁻¹ : U) : ZMod p) * x₁ = 1 := x₁.inv_mul
    have e2 : ((x₂⁻¹ : U) : ZMod p) * x₂ = 1 := x₂.inv_mul
    have f1 : ((y₁⁻¹ : U) : ZMod p) * y₁ = 1 := y₁.inv_mul
    have f2 : ((y₂⁻¹ : U) : ZMod p) * y₂ = 1 := y₂.inv_mul
    have G : ((x₁ : ZMod p) + x₂) * ((y₁ : ZMod p) * y₂) =
        ((y₁ : ZMod p) + y₂) * ((x₁ : ZMod p) * x₂) := by
      linear_combination ((x₁ : ZMod p) * x₂ * y₁ * y₂) * h2 - ((x₂ : ZMod p) * y₁ * y₂) * e1 -
        ((x₁ : ZMod p) * y₁ * y₂) * e2 + ((y₂ : ZMod p) * x₁ * x₂) * f1 +
        ((y₁ : ZMod p) * x₁ * x₂) * f2
    have G' : ((x₁ : ZMod p) + x₂) * ((y₁ : ZMod p) * y₂ - (x₁ : ZMod p) * x₂) = 0 := by
      linear_combination G - ((x₁ : ZMod p) * x₂) * h1
    simp only [mem_union, mem_image, mem_univ, true_and]
    rcases mul_eq_zero.1 G' with h0 | hP
    · -- `x₁ + x₂ = 0`
      right
      refine ⟨(x₁, y₁), ?_⟩
      have hx : x₂ = -x₁ := Units.ext (by
        rw [Units.val_neg]; linear_combination h0)
      have hy : y₂ = -y₁ := Units.ext (by
        rw [Units.val_neg]; linear_combination h0 - h1)
      simp [g₃, hx, hy]
    · -- `x₁ x₂ = y₁ y₂`
      have hprod : ((y₁ : ZMod p) - x₁) * ((y₁ : ZMod p) - x₂) = 0 := by
        linear_combination (-(y₁ : ZMod p)) * h1 - hP
      rcases mul_eq_zero.1 hprod with ha | hb
      · left; left
        refine ⟨(x₁, x₂), ?_⟩
        have hy1 : y₁ = x₁ := Units.ext (by linear_combination ha)
        have hy2 : y₂ = x₂ := Units.ext (by linear_combination -h1 - ha)
        simp [g₁, hy1, hy2]
      · left; right
        refine ⟨(x₁, x₂), ?_⟩
        have hy1 : y₁ = x₂ := Units.ext (by linear_combination hb)
        have hy2 : y₂ = x₁ := Units.ext (by linear_combination -h1 - hb)
        simp [g₂, hy1, hy2]
  calc fourCount p ≤ (univ.image g₁ ∪ univ.image g₂ ∪ univ.image g₃).card := card_le_card hsub
    _ ≤ (univ.image g₁).card + (univ.image g₂).card + (univ.image g₃).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (p - 1) ^ 2 + (p - 1) ^ 2 + (p - 1) ^ 2 := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
          exact card_image_le.trans (by rw [card_univ, hU])
    _ = 3 * (p - 1) ^ 2 := by ring
