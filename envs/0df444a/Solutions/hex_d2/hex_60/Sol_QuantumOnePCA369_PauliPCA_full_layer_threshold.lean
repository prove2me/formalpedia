-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.full_layer_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:41:06.689196+00:00
-- url     : https://prove2.me/submissions/462c399f-cd15-4ac3-8231-e20997be84cb

import Mathlib
namespace QuantumOnePCA369.PauliPCA.L0aux
theorem pow_le_iff (m : ℕ) (k : ℝ) (hk : 0 < k) :
    (2 : ℝ) ^ m ≤ k ↔ (m : ℝ) ≤ Real.logb 2 k := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) hk, Real.rpow_natCast]
theorem layer_threshold (n : ℕ) (k : ℝ) (hk : 1 ≤ k) :
    (∀ ℓ : ℕ, ℓ ≤ n → ((2 : ℝ) ^ (n - ℓ) ≤ k ↔ ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ ℓ)) ∧
    ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ n ∧
    (k < 2 ^ n → 1 ≤ ⌈(n : ℝ) - Real.logb 2 k⌉₊) := by
  have hk0 : 0 < k := by linarith
  have hlog : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk
  refine ⟨fun ℓ hℓ => ?_, ?_, fun hlt => ?_⟩
  · rw [pow_le_iff _ _ hk0, Nat.ceil_le, Nat.cast_sub hℓ]
    constructor <;> intro h <;> linarith
  · rw [Nat.ceil_le]; linarith
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have : (2 : ℝ) ^ n ≤ k := by rw [pow_le_iff _ _ hk0]; linarith
    linarith
end QuantumOnePCA369.PauliPCA.L0aux
theorem solution :
    ∀ (n : ℕ) (k : ℝ), 1 ≤ k → (∀ ℓ : ℕ, ℓ ≤ n → ((2 : ℝ) ^ (n - ℓ) ≤ k ↔ ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ ℓ)) ∧ ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ n ∧ (k < 2 ^ n → 1 ≤ ⌈(n : ℝ) - Real.logb 2 k⌉₊) := by
  intro n k hk
  exact QuantumOnePCA369.PauliPCA.L0aux.layer_threshold n k hk
