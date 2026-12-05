-- Prove2me | solution 1 for SupplierLearning.lemma_1_b
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:22:54.830906+00:00
-- url     : https://prove2.me/submissions/4da060ca-6cfa-42c4-a28c-7fce7c2e471e

import Definitions.hex_35.hex_a0.Def_SupplierLearning_SupplierType
import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_c1.hex_2c.Def_SupplierLearning_Params_rate
import Definitions.hex_96.hex_6e.Def_SupplierLearning_Term
import Definitions.hex_a1.hex_21.Def_SupplierLearning_Params_termBuyerPayoff
import Definitions.hex_aa.hex_a6.Def_SupplierLearning_Params_typeSurplus
import Definitions.hex_93.hex_c3.Def_SupplierLearning_Params_firstBestOne
import Definitions.hex_a2.hex_c9.Def_SupplierLearning_Params_firstBestTwo
import Definitions.hex_8f.hex_39.Def_SupplierLearning_Params_firstBestTerm
import Definitions.hex_64.hex_cc.Def_SupplierLearning_Params_publicPayoff

open SupplierLearning

/-- The type surplus as the first-best value minus a positive definite form. -/
lemma SupplierLearning.surplus_gap (P : Params) (θ : SupplierType)
    (hθ : P.δ * P.ρ * P.rate θ ^ 2 < 4) (q y z : ℝ) :
    P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) -
        P.typeSurplus θ q y z =
      (q - P.firstBestOne θ - P.δ * P.ρ * P.rate θ * (y - P.firstBestTwo θ true) / 2) ^ 2 +
        P.δ * P.ρ * (1 - P.δ * P.ρ * P.rate θ ^ 2 / 4) * (y - P.firstBestTwo θ true) ^ 2 +
        P.δ * (1 - P.ρ) * (z - P.firstBestTwo θ false) ^ 2 := by
  have hD : (4 - P.δ * P.ρ * P.rate θ ^ 2) ≠ 0 := by linarith
  set c := P.cost θ
  set r := P.rate θ
  have h0 : P.firstBestTwo θ false = (P.a₂ - c) / 2 := by
    simp [Params.firstBestTwo, outcomeValue, c]; ring
  have h1 : P.firstBestTwo θ true = (2 * (P.a₂ - c) + r * (P.a₁ - c)) / (4 - P.δ * P.ρ * r ^ 2) := by
    simp [Params.firstBestTwo, outcomeValue, c, r]
  have hq : P.firstBestOne θ =
      (2 * (P.a₁ - c) + P.δ * P.ρ * r * (P.a₂ - c)) / (4 - P.δ * P.ρ * r ^ 2) := rfl
  set q0 := P.firstBestOne θ
  set y0 := P.firstBestTwo θ true
  set z0 := P.firstBestTwo θ false
  set D := 4 - P.δ * P.ρ * r ^ 2 with hDdef
  have hqD : q0 * D = 2 * (P.a₁ - c) + P.δ * P.ρ * r * (P.a₂ - c) := by
    rw [hq]; field_simp
  have hyD : y0 * D = 2 * (P.a₂ - c) + r * (P.a₁ - c) := by
    rw [h1]; field_simp
  have eq : 2 * q0 = (P.a₁ - c) + P.δ * P.ρ * r * y0 := by
    apply mul_right_cancel₀ hD
    linear_combination 2 * hqD - P.δ * P.ρ * r * hyD
  have ey : 2 * y0 = (P.a₂ - c) + r * q0 := by
    apply mul_right_cancel₀ hD
    linear_combination 2 * hyD - r * hqD
  simp only [Params.typeSurplus]
  rw [h0]
  linear_combination (q - q0) * eq + P.δ * P.ρ * (y - y0) * ey

theorem solution (P : SupplierLearning.Params) (hP : P.Standing) (θ : SupplierLearning.SupplierType)
    (hθ : P.δ * P.ρ * P.rate θ ^ 2 < 4) :
    (∀ q y z,
      P.typeSurplus θ q y z ≤
          P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) ∧
        (P.typeSurplus θ q y z =
            P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) →
          q = P.firstBestOne θ ∧ y = P.firstBestTwo θ true ∧ z = P.firstBestTwo θ false)) ∧
    P.publicPayoff θ (P.firstBestTerm θ) = 0 ∧
    P.termBuyerPayoff (P.firstBestTerm θ) =
      P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) ∧
    ∀ t : SupplierLearning.Term, 0 ≤ P.publicPayoff θ t →
      P.termBuyerPayoff t ≤ P.termBuyerPayoff (P.firstBestTerm θ) ∧
        (P.termBuyerPayoff t = P.termBuyerPayoff (P.firstBestTerm θ) →
          t.q₁ = P.firstBestOne θ ∧ (∀ Λ, t.q₂ Λ = P.firstBestTwo θ Λ) ∧
            P.publicPayoff θ t = 0) := by
  have hA : 0 < P.δ * P.ρ := mul_pos hP.δ_pos hP.ρ_pos
  have hB : 0 < 1 - P.δ * P.ρ * P.rate θ ^ 2 / 4 := by linarith
  have hC : 0 < P.δ * (1 - P.ρ) := mul_pos hP.δ_pos (by linarith [hP.ρ_lt_one])
  have hmax : ∀ q y z,
      P.typeSurplus θ q y z ≤
          P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) ∧
        (P.typeSurplus θ q y z =
            P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) →
          q = P.firstBestOne θ ∧ y = P.firstBestTwo θ true ∧ z = P.firstBestTwo θ false) := by
    intro q y z
    have hg := SupplierLearning.surplus_gap P θ hθ q y z
    set u := q - P.firstBestOne θ - P.δ * P.ρ * P.rate θ * (y - P.firstBestTwo θ true) / 2
    have h1 := sq_nonneg u
    have h2 := mul_nonneg (mul_pos hA hB).le (sq_nonneg (y - P.firstBestTwo θ true))
    have h3 := mul_nonneg hC.le (sq_nonneg (z - P.firstBestTwo θ false))
    refine ⟨by linarith, fun he => ?_⟩
    have hy2 : (y - P.firstBestTwo θ true) ^ 2 = 0 := by
      have : P.δ * P.ρ * (1 - P.δ * P.ρ * P.rate θ ^ 2 / 4) * (y - P.firstBestTwo θ true) ^ 2 = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_pos hA hB).ne'
      · exact h
    have hz2 : (z - P.firstBestTwo θ false) ^ 2 = 0 := by
      have : P.δ * (1 - P.ρ) * (z - P.firstBestTwo θ false) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hC.ne'
      · exact h
    have hy : y = P.firstBestTwo θ true := by nlinarith [pow_eq_zero_iff (n := 2) (a := y - P.firstBestTwo θ true) two_ne_zero |>.1 hy2]
    have hz : z = P.firstBestTwo θ false := by nlinarith [pow_eq_zero_iff (n := 2) (a := z - P.firstBestTwo θ false) two_ne_zero |>.1 hz2]
    have hu : u ^ 2 = 0 := by rw [hy2, hz2] at hg; linarith
    have hu0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hu
    refine ⟨?_, hy, hz⟩
    simp only [u, hy, sub_self, mul_zero, zero_div, sub_zero] at hu0
    linarith
  have hsum : ∀ t : SupplierLearning.Term,
      P.termBuyerPayoff t + P.publicPayoff θ t = P.typeSurplus θ t.q₁ (t.q₂ true) (t.q₂ false) := by
    intro t
    simp only [Params.termBuyerPayoff, Params.publicPayoff, Params.typeSurplus,
      Params.expectOutcome, Params.learnedCost, outcomeValue]
    ring
  have hpub : P.publicPayoff θ (P.firstBestTerm θ) = 0 := by
    simp only [Params.publicPayoff, Params.firstBestTerm, Params.expectOutcome]
    ring
  have hbuy : P.termBuyerPayoff (P.firstBestTerm θ) =
      P.typeSurplus θ (P.firstBestOne θ) (P.firstBestTwo θ true) (P.firstBestTwo θ false) := by
    have := hsum (P.firstBestTerm θ)
    rw [hpub] at this
    simpa [Params.firstBestTerm] using this
  refine ⟨hmax, hpub, hbuy, fun t ht => ?_⟩
  have hs := hsum t
  obtain ⟨hle, heq⟩ := hmax t.q₁ (t.q₂ true) (t.q₂ false)
  refine ⟨by linarith, fun he => ?_⟩
  have hp0 : P.publicPayoff θ t = 0 := by linarith
  obtain ⟨h1, h2, h3⟩ := heq (by linarith)
  refine ⟨h1, fun Λ => ?_, hp0⟩
  cases Λ
  · exact h3
  · exact h2
