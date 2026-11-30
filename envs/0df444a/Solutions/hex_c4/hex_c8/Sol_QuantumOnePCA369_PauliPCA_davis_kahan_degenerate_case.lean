-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_degenerate_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:17:38.058259+00:00
-- url     : https://prove2.me/submissions/4e290511-7543-4a65-b11b-3aecdb5cc187

import Mathlib
namespace QuantumOnePCA369.PauliPCA.VCaux
theorem degenerate_case (lam Δ e x : ℝ) (hΔ : 0 < Δ) (hlam : Δ ≤ lam) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (he : Δ * x ≤ e) :
    1 - x + x ^ 2 ≤ lam / Δ * (1 - x) + e ^ 2 / Δ ^ 2 ∧ (3 : ℝ) / 4 ≤ 1 - x + x ^ 2 := by
  constructor
  · have h1 : 1 - x ≤ lam / Δ * (1 - x) := by
      have : 1 ≤ lam / Δ := by rw [le_div_iff₀ hΔ]; linarith
      nlinarith
    have h2 : x ^ 2 ≤ e ^ 2 / Δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hDx : 0 ≤ Δ * x := by positivity
      have : (Δ * x) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hDx he 2
      nlinarith
    linarith
  · nlinarith [sq_nonneg (x - 1 / 2)]
end QuantumOnePCA369.PauliPCA.VCaux
theorem solution :
    ∀ (lam Δ e x : ℝ), 0 < Δ → Δ ≤ lam → 0 ≤ x → x ≤ 1 → Δ * x ≤ e → 1 - x + x ^ 2 ≤ lam / Δ * (1 - x) + e ^ 2 / Δ ^ 2 ∧ (3 : ℝ) / 4 ≤ 1 - x + x ^ 2 := by
  intro lam Δ e x hΔ hlam hx0 hx1 he
  exact QuantumOnePCA369.PauliPCA.VCaux.degenerate_case lam Δ e x hΔ hlam hx0 hx1 he
