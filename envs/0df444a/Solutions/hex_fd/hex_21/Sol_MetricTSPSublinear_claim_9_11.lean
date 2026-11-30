-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:03.105386+00:00
-- url     : https://prove2.me/submissions/d4c68016-f432-4c04-9866-2ca1d1e99595

import Mathlib

theorem solution (μ σ Mhat ε EZ Zhat : ℝ) (hμ : 0 ≤ μ) (hσ : 0 < σ) (hM : 0 ≤ Mhat) (hε : 0 ≤ ε)
    (hlow : μ - 5 * (ε * (2 * Mhat / σ)) / 4 ≤ EZ)
    (hup : EZ ≤ 2 * μ + ε * (2 * Mhat / σ) / 8)
    (hconc : |Zhat - EZ| ≤ ε * (2 * Mhat / σ) / 8) :
    σ / 2 * μ / 2 - ε * Mhat ≤ σ / 4 * max 0 (Zhat - ε * (2 * Mhat / σ) / 4) ∧
      σ / 4 * max 0 (Zhat - ε * (2 * Mhat / σ) / 4) ≤ σ / 2 * μ := by
  set U := 2 * Mhat / σ with hU
  have hU0 : 0 ≤ U := by positivity
  have hεU : 0 ≤ ε * U := mul_nonneg hε hU0
  have hσU : σ * U = 2 * Mhat := by rw [hU]; field_simp
  obtain ⟨hc1, hc2⟩ := abs_le.mp hconc
  constructor
  · -- lower bound
    have h1 : μ - 13 * (ε * U) / 8 ≤ Zhat - ε * U / 4 := by linarith
    have h2 : σ / 4 * (μ - 13 * (ε * U) / 8) ≤ σ / 4 * max 0 (Zhat - ε * U / 4) :=
      mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) (by positivity)
    have h3 : σ / 4 * (μ - 13 * (ε * U) / 8) = σ / 2 * μ / 2 - 13 * ε * (σ * U) / 32 := by ring
    rw [h3, hσU] at h2
    nlinarith
  · -- upper bound
    have h1 : Zhat - ε * U / 4 ≤ 2 * μ := by linarith
    have h2 : max 0 (Zhat - ε * U / 4) ≤ 2 * μ := max_le (by linarith) h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ σ / 4)
    linarith
