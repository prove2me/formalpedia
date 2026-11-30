-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.noise_budget_choice_of_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:05:50.194569+00:00
-- url     : https://prove2.me/submissions/7bf7c9fd-8b35-4269-9466-067c6b525492

import Mathlib
namespace QuantumOnePCA369.PauliPCA.MCaux
theorem noise_budget (n : ℕ) (k L M Δ ε : ℝ) (a : ℕ → ℝ) (hk : 0 ≤ k) (_hL : 0 ≤ L)
    (hM : 0 < M) (hΔ : 0 < Δ) (hε : 0 < ε) (ha : ∀ ℓ, ℓ < n → a ℓ ≤ 1728 * k * L / M)
    (hMchoice : 1728 * k ^ 2 * n * L / (Δ * ε) ≤ M) :
    k / Δ * ∑ ℓ ∈ Finset.range n, a ℓ ≤ ε := by
  have hsum : ∑ ℓ ∈ Finset.range n, a ℓ ≤ n * (1728 * k * L / M) := by
    calc ∑ ℓ ∈ Finset.range n, a ℓ ≤ ∑ ℓ ∈ Finset.range n, (1728 * k * L / M) :=
          Finset.sum_le_sum fun ℓ hℓ => ha ℓ (Finset.mem_range.1 hℓ)
      _ = n * (1728 * k * L / M) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : k / Δ * ∑ ℓ ∈ Finset.range n, a ℓ ≤ k / Δ * (n * (1728 * k * L / M)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 : k / Δ * (n * (1728 * k * L / M)) = 1728 * k ^ 2 * n * L / (Δ * ε) * ε / M := by
    field_simp
  have h3 : 1728 * k ^ 2 * n * L / (Δ * ε) * ε / M ≤ ε := by
    rw [div_le_iff₀ hM]
    nlinarith
  linarith
end QuantumOnePCA369.PauliPCA.MCaux
theorem solution :
    ∀ (n : ℕ) (k L M Δ ε : ℝ) (a : ℕ → ℝ), 0 ≤ k → 0 ≤ L → 0 < M → 0 < Δ → 0 < ε → (∀ ℓ, ℓ < n → a ℓ ≤ 1728 * k * L / M) → 1728 * k ^ 2 * n * L / (Δ * ε) ≤ M → k / Δ * ∑ ℓ ∈ Finset.range n, a ℓ ≤ ε := by
  intro n k L M Δ ε a hk hL hM hΔ hε ha hMc
  exact QuantumOnePCA369.PauliPCA.MCaux.noise_budget n k L M Δ ε a hk hL hM hΔ hε ha hMc
