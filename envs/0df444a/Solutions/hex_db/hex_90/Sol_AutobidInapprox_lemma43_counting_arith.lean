-- Prove2me | solution 1 for AutobidInapprox.lemma43_counting_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:48:30.284993+00:00
-- url     : https://prove2.me/submissions/37d45eb9-a8bd-4657-ab41-950e74aa7605

import Mathlib

theorem solution (lam M K σ f : ℝ) (hlam : 0 < lam) (hM : 0 < M) (hK : 0 < K)
    (hσ : 1 < σ) :
    ((lam * M * σ / K + 1) * (1 - f) + f ≤ 2 * M * σ / K + 1 → (lam - 2) / lam ≤ f) ∧
    ((lam * M * (σ - 1) / K + 1) * (1 - f) + f ≤ 2 * M * σ / K + 1 →
      1 - 2 * σ / (lam * (σ - 1)) ≤ f) := by
  have hσ0 : 0 < σ - 1 := by linarith
  constructor
  · intro h
    have h1 : lam * M * σ / K * (1 - f) ≤ 2 * M * σ / K := by nlinarith
    have hb : 0 < M * σ / K := by positivity
    have h2 : lam * (1 - f) * (M * σ / K) ≤ 2 * (M * σ / K) := by
      have e1 : lam * M * σ / K * (1 - f) = lam * (1 - f) * (M * σ / K) := by ring
      have e2 : 2 * M * σ / K = 2 * (M * σ / K) := by ring
      linarith
    have h3 : lam * (1 - f) ≤ 2 := le_of_mul_le_mul_right h2 hb
    rw [div_le_iff₀ hlam]
    linarith
  · intro h
    have h1 : lam * M * (σ - 1) / K * (1 - f) ≤ 2 * M * σ / K := by nlinarith
    have hb : 0 < M / K := by positivity
    have h2 : lam * (σ - 1) * (1 - f) * (M / K) ≤ 2 * σ * (M / K) := by
      have e1 : lam * M * (σ - 1) / K * (1 - f) = lam * (σ - 1) * (1 - f) * (M / K) := by ring
      have e2 : 2 * M * σ / K = 2 * σ * (M / K) := by ring
      linarith
    have h3 : lam * (σ - 1) * (1 - f) ≤ 2 * σ := le_of_mul_le_mul_right h2 hb
    have hd : 0 < lam * (σ - 1) := by positivity
    have h4 : 1 - f ≤ 2 * σ / (lam * (σ - 1)) := by
      rw [le_div_iff₀ hd]; linarith
    linarith
