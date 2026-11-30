-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma43_layer_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:12:24.96467+00:00
-- url     : https://prove2.me/submissions/0ebb04e4-1451-480f-ac55-bb287df9ba08

import Mathlib
namespace QuantumOnePCA369.PauliPCA.LL43aux
theorem lemma43_layer_log_bound (n ℓ : ℕ) (k Δ ε δ : ℝ) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : ℓ < n) :
    ((ℓ : ℝ) + 1) * Real.log (k * n / ((ε * Δ / n) / 2 ^ ℓ * δ)) ≤
      (n : ℝ) ^ 2 * Real.log ((n : ℝ) ^ 2 * k / (Δ * ε * δ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le ℓ) hℓ))
  have hn0 : (0 : ℝ) < n := by linarith
  have hℓn : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hℓ
  set X := (n : ℝ) ^ 2 * k / (Δ * ε * δ) with hX
  have hprod1 : Δ * ε * δ ≤ 1 := by
    have h1 : Δ * ε ≤ 1 := mul_le_one₀ hΔ1 hε.le hε1
    exact mul_le_one₀ h1 hδ.le hδ1
  have hprod0 : 0 < Δ * ε * δ := by positivity
  have hXn : (n : ℝ) ^ 2 ≤ X := by
    rw [hX, le_div_iff₀ hprod0]
    have : (n : ℝ) ^ 2 * (Δ * ε * δ) ≤ (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hprod1 (by positivity : (0:ℝ) ≤ (n : ℝ) ^ 2)
      simpa using this
    nlinarith [sq_nonneg (n : ℝ)]
  have hX1 : 1 ≤ X := le_trans (by nlinarith) hXn
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have harg : k * n / ((ε * Δ / n) / 2 ^ ℓ * δ) = 2 ^ ℓ * X := by
    rw [hX]; field_simp
  rw [harg, Real.log_mul (by positivity) hX0.ne', Real.log_pow]
  have h2 : (ℓ : ℝ) * Real.log 2 ≤ (ℓ : ℝ) * Real.log X := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · simp [h]
    · have hn2 : (2 : ℝ) ≤ n := by
        have : 2 ≤ n := by omega
        exact_mod_cast this
      have : (2 : ℝ) ≤ X := le_trans (by nlinarith) hXn
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) this) (Nat.cast_nonneg ℓ)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hsq : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hA : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) * Real.log 2 + Real.log X) ≤
      ((ℓ : ℝ) + 1) * (((ℓ : ℝ) + 1) * Real.log X) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  calc ((ℓ : ℝ) + 1) * ((ℓ : ℝ) * Real.log 2 + Real.log X)
      ≤ ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) * Real.log X := by linarith
    _ ≤ (n : ℝ) ^ 2 * Real.log X := mul_le_mul_of_nonneg_right hsq hlogX
end QuantumOnePCA369.PauliPCA.LL43aux
theorem solution :
    ∀ (n ℓ : ℕ) (k Δ ε δ : ℝ), 1 ≤ k → 0 < Δ → Δ ≤ 1 → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → ℓ < n → ((ℓ : ℝ) + 1) * Real.log (k * n / ((ε * Δ / n) / 2 ^ ℓ * δ)) ≤ (n : ℝ) ^ 2 * Real.log ((n : ℝ) ^ 2 * k / (Δ * ε * δ)) := by
  intro n ℓ k Δ ε δ h1 h2 h3 h4 h5 h6 h7 h8
  exact QuantumOnePCA369.PauliPCA.LL43aux.lemma43_layer_log_bound n ℓ k Δ ε δ h1 h2 h3 h4 h5 h6 h7 h8
