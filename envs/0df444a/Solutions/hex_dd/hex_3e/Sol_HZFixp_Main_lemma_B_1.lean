-- Prove2me | solution 1 for HZFixp.Main.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:29:31.141257+00:00
-- url     : https://prove2.me/submissions/8f1eb818-7f7d-49f0-b06b-123d89698f20

import Mathlib
import Definitions.hex_ca.hex_e3.Def_HZFixp_Main_Gates

open HZFixp.Main

/-- `Q` is positive when both shifted inputs are positive and `ρ ∈ (0, 1)`. -/
theorem harmQ_pos {ρ y A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hA : 0 < y + A) (hB : 0 < y + B) :
    0 < harmQ ρ y A B := by
  unfold harmQ
  have := div_pos hρ₀ hA
  have := div_pos (sub_pos.2 hρ₁) hB
  linarith

/-- Derivative of `Q` in `y`. -/
theorem harmQ_hasDerivAt {ρ y A B : ℝ} (hA : y + A ≠ 0) (hB : y + B ≠ 0) :
    HasDerivAt (fun t => harmQ ρ t A B) (-ρ / (y + A) ^ 2 - (1 - ρ) / (y + B) ^ 2) y := by
  have h1 : HasDerivAt (fun t => t + A) 1 y := (hasDerivAt_id y).add_const A
  have h2 : HasDerivAt (fun t => t + B) 1 y := (hasDerivAt_id y).add_const B
  have e : (fun t => harmQ ρ t A B) = fun t => ρ * (t + A)⁻¹ + (1 - ρ) * (t + B)⁻¹ := by
    funext t; simp [harmQ, div_eq_mul_inv]
  rw [e]
  exact (((h1.inv hA).const_mul ρ).add ((h2.inv hB).const_mul (1 - ρ))).congr_deriv (by ring)

/-- Derivative of `f = 1/Q − y` in `y`: `ρ(1−ρ)(B−A)²/(y+ρB+(1−ρ)A)²`. -/
theorem harmF_hasDerivAt {ρ y A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hA : 0 < y + A)
    (hB : 0 < y + B) :
    HasDerivAt (fun t => harmF ρ t A B)
      (ρ * (1 - ρ) * (B - A) ^ 2 / (y + ρ * B + (1 - ρ) * A) ^ 2) y := by
  have hQ := harmQ_pos hρ₀ hρ₁ hA hB
  have e : (fun t => harmF ρ t A B) = fun t => (harmQ ρ t A B)⁻¹ - t := by
    funext t; simp [harmF, one_div]
  rw [e]
  refine (((harmQ_hasDerivAt (ρ := ρ) hA.ne' hB.ne').inv hQ.ne').sub (hasDerivAt_id y)).congr_deriv ?_
  have hL : 0 < y + ρ * B + (1 - ρ) * A := by nlinarith
  have hQe : harmQ ρ y A B = (y + ρ * B + (1 - ρ) * A) / ((y + A) * (y + B)) := by
    unfold harmQ; field_simp; ring
  rw [hQe, div_pow, div_div_eq_mul_div, div_sub_one (by positivity), div_left_inj' (by positivity)]
  field_simp
  ring

theorem harmF_deriv_eq {ρ y A B : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hA : 0 < y + A)
    (hB : 0 < y + B) :
    deriv (fun t => harmF ρ t A B) y =
      ρ * (1 - ρ) * (B - A) ^ 2 / (y + ρ * B + (1 - ρ) * A) ^ 2 :=
  (harmF_hasDerivAt hρ₀ hρ₁ hA hB).deriv

/-- `H_ρ` is monotone in both arguments when `1 + A, 1 + B > 0`. -/
theorem harmH_mono {ρ A B A' B' : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hA : 0 < 1 + A)
    (hB : 0 < 1 + B) (hAA : A ≤ A') (hBB : B ≤ B') : harmH ρ A B ≤ harmH ρ A' B' := by
  unfold harmH
  have hS' := harmQ_pos (y := 1) hρ₀ hρ₁ (by linarith : 0 < 1 + A') (by linarith : 0 < 1 + B')
  unfold harmQ at hS'
  have h1 : ρ / (1 + A') ≤ ρ / (1 + A) := div_le_div_of_nonneg_left hρ₀.le hA (by linarith)
  have h2 : (1 - ρ) / (1 + B') ≤ (1 - ρ) / (1 + B) :=
    div_le_div_of_nonneg_left (by linarith) hB (by linarith)
  have := inv_anti₀ hS' (add_le_add h1 h2)
  linarith

theorem solution (ρ a₁ b₁ a₂ b₂ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (h₂ : b₁ < a₂) (h₃ : a₂ < b₂) :
    0 < harmM0 ρ a₁ b₁ a₂ b₂ ∧
    ∀ A ∈ Set.Icc a₁ b₁, ∀ B ∈ Set.Icc a₂ b₂,
      harmF ρ 1 A B = harmH ρ A B ∧
      (∀ ℓ u : ℝ, 0 < ℓ → ℓ ≤ harmH ρ a₁ a₂ → harmH ρ b₁ b₂ ≤ u → harmH ρ A B ∈ Set.Icc ℓ u) ∧
      ∀ y ∈ Set.Icc (0.999 : ℝ) 1.001,
        0 < harmQ ρ y A B ∧
        harmM0 ρ a₁ b₁ a₂ b₂ ≤ deriv (fun t => harmF ρ t A B) y ∧
        deriv (fun t => harmF ρ t A B) y ≤ harmMf ρ a₁ b₁ a₂ b₂ := by
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ₁
  have hρρ : 0 < ρ * (1 - ρ) := mul_pos hρ₀ hρ'
  refine ⟨?_, ?_⟩
  · unfold harmM0
    have : 0 < 1.001 + ρ * b₂ + (1 - ρ) * b₁ := by nlinarith
    positivity
  intro A ⟨hA₁, hA₂⟩ B ⟨hB₁, hB₂⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [harmF, harmH, harmQ, one_div]
  · intro ℓ u _ hℓ hu
    exact ⟨hℓ.trans (harmH_mono hρ₀ hρ₁ (by linarith) (by linarith) hA₁ hB₁),
      (harmH_mono hρ₀ hρ₁ (by linarith) (by linarith) hA₂ hB₂).trans hu⟩
  intro y ⟨hy₁, hy₂⟩
  have hA : 0 < y + A := by linarith
  have hB : 0 < y + B := by linarith
  refine ⟨harmQ_pos hρ₀ hρ₁ hA hB, ?_, ?_⟩ <;> rw [harmF_deriv_eq hρ₀ hρ₁ hA hB]
  · unfold harmM0
    have hd : 0 < a₂ - b₁ := by linarith
    have hL : 0 < y + ρ * B + (1 - ρ) * A := by nlinarith
    have hLu : y + ρ * B + (1 - ρ) * A ≤ 1.001 + ρ * b₂ + (1 - ρ) * b₁ := by nlinarith
    have hnum : ρ * (1 - ρ) * (a₂ - b₁) ^ 2 ≤ ρ * (1 - ρ) * (B - A) ^ 2 := by
      have : (a₂ - b₁) ^ 2 ≤ (B - A) ^ 2 := pow_le_pow_left₀ hd.le (by linarith) 2
      nlinarith
    calc ρ * (1 - ρ) * (a₂ - b₁) ^ 2 / (1.001 + ρ * b₂ + (1 - ρ) * b₁) ^ 2
        ≤ ρ * (1 - ρ) * (B - A) ^ 2 / (1.001 + ρ * b₂ + (1 - ρ) * b₁) ^ 2 := by
          gcongr
      _ ≤ ρ * (1 - ρ) * (B - A) ^ 2 / (y + ρ * B + (1 - ρ) * A) ^ 2 := by
          gcongr
  · unfold harmMf
    have hL : 0 < 0.999 + ρ * a₂ + (1 - ρ) * a₁ := by nlinarith
    have hLl : 0.999 + ρ * a₂ + (1 - ρ) * a₁ ≤ y + ρ * B + (1 - ρ) * A := by nlinarith
    have hd : 0 ≤ B - A := by linarith
    calc ρ * (1 - ρ) * (B - A) ^ 2 / (y + ρ * B + (1 - ρ) * A) ^ 2
        ≤ ρ * (1 - ρ) * (b₂ - a₁) ^ 2 / (y + ρ * B + (1 - ρ) * A) ^ 2 := by
          gcongr
      _ ≤ ρ * (1 - ρ) * (b₂ - a₁) ^ 2 / (0.999 + ρ * a₂ + (1 - ρ) * a₁) ^ 2 := by
          gcongr
