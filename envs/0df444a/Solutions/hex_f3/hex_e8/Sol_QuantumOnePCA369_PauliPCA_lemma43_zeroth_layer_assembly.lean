-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma43_zeroth_layer_assembly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:24.672295+00:00
-- url     : https://prove2.me/submissions/990765ea-c77f-4079-b75a-304b0d66a3a7

import Mathlib
namespace QuantumOnePCA369.PauliPCA.ZA0aux
theorem lemma43_zeroth_layer_assembly (n : ℕ) (C k lam Δ a p η S e : ℝ) (hC : 1 ≤ C)
    (hk : 0 < k) (hnk : (n : ℝ) ≤ k) (hΔk : 1 / Δ ≤ k) (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hp : 0 ≤ p) (hη : 0 ≤ η) (hS : 0 ≤ S)
    (ha : a ≤ C * Real.exp (C * n / k) * (n * p / lam + n * η / (lam * k) + k / lam * S)) :
    lam / Δ * a + e ^ 2 / Δ ^ 2 ≤
      C * Real.exp C * (n * p / Δ + n * η / (Δ * k) + k / Δ * (S + e ^ 2)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : Real.exp (C * n / k) ≤ Real.exp C := by
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]
    have : (n : ℝ) / k ≤ 1 := (div_le_one hk).2 hnk
    nlinarith
  have hCe : 1 ≤ C * Real.exp C := by
    have : 1 ≤ Real.exp C := Real.one_le_exp (by linarith)
    nlinarith
  set T := n * p / Δ + n * η / (Δ * k) + k / Δ * S with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : lam / Δ * a ≤ C * Real.exp (C * n / k) * T := by
    have hlD : 0 ≤ lam / Δ := by positivity
    have := mul_le_mul_of_nonneg_left ha hlD
    refine this.trans (le_of_eq ?_)
    rw [hT]; field_simp
  have h2 : C * Real.exp (C * n / k) * T ≤ C * Real.exp C * T := by
    apply mul_le_mul_of_nonneg_right _ hT0
    exact mul_le_mul_of_nonneg_left hexp (by linarith)
  have h3 : e ^ 2 / Δ ^ 2 ≤ k / Δ * e ^ 2 := by
    have he : 0 ≤ e ^ 2 := sq_nonneg e
    have hkΔ : 1 ≤ k * Δ := by
      have := (div_le_iff₀ hΔ).1 hΔk
      linarith
    have heq : k / Δ * e ^ 2 = (k * Δ) * e ^ 2 / Δ ^ 2 := by field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h4 : k / Δ * e ^ 2 ≤ C * Real.exp C * (k / Δ * e ^ 2) := by
    have : 0 ≤ k / Δ * e ^ 2 := by positivity
    nlinarith
  have hsplit : C * Real.exp C * (n * p / Δ + n * η / (Δ * k) + k / Δ * (S + e ^ 2))
      = C * Real.exp C * T + C * Real.exp C * (k / Δ * e ^ 2) := by
    rw [hT]; ring
  rw [hsplit]
  linarith
end QuantumOnePCA369.PauliPCA.ZA0aux
theorem solution :
    ∀ (n : ℕ) (C k lam Δ a p η S e : ℝ), 1 ≤ C → 0 < k → (n : ℝ) ≤ k → 1 / Δ ≤ k → 0 < lam → 0 < Δ → 0 ≤ p → 0 ≤ η → 0 ≤ S → a ≤ C * Real.exp (C * n / k) * (n * p / lam + n * η / (lam * k) + k / lam * S) → lam / Δ * a + e ^ 2 / Δ ^ 2 ≤ C * Real.exp C * (n * p / Δ + n * η / (Δ * k) + k / Δ * (S + e ^ 2)) := by
  intro n C k lam Δ a p η S e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact QuantumOnePCA369.PauliPCA.ZA0aux.lemma43_zeroth_layer_assembly n C k lam Δ a p η S e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
