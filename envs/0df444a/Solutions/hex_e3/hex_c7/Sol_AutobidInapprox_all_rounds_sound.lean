-- Prove2me | solution 1 for AutobidInapprox.all_rounds_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:32:11.99153+00:00
-- url     : https://prove2.me/submissions/f7cd7340-41b7-4cc7-ab41-54cd8507bf08

import Mathlib

theorem solution (T : ℕ) (hT : 1 ≤ T) (m : ℕ → ℝ) (B : ℝ)
    (h1 : ∀ t ∈ Finset.Icc 1 T, 1 ≤ m t)
    (havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, m t ≤ 1 + B) :
    (∀ t ∈ Finset.Icc 1 T, m t ≤ 1 + T * B) ∧
      (∀ M σ K ε : ℝ, 0 < K → 0 < ε → B = 2 * M * σ / K → 2 * T * M * σ / ε ≤ K →
        ∀ t ∈ Finset.Icc 1 T, m t ≤ 1 + ε) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ t ∈ Finset.Icc 1 T, m t ≤ T * (1 + B) := by
    rw [one_div, inv_mul_le_iff₀ hT0] at havg; exact havg
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hfirst : ∀ t ∈ Finset.Icc 1 T, m t ≤ 1 + T * B := by
    intro t ht
    -- Σ (m τ - 1) ≥ m t - 1, since every term is ≥ 0
    have hnn : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ m τ - 1 := fun τ hτ => by linarith [h1 τ hτ]
    have hsingle : m t - 1 ≤ ∑ τ ∈ Finset.Icc 1 T, (m τ - 1) :=
      Finset.single_le_sum hnn ht
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_one] at hsingle
    nlinarith
  refine ⟨hfirst, fun M σ K ε hK hε hB hKbig t ht => ?_⟩
  have h := hfirst t ht
  have hTB : (T : ℝ) * B ≤ ε := by
    rw [hB, ← mul_div_assoc, div_le_iff₀ hK]
    rw [div_le_iff₀ hε] at hKbig
    nlinarith
  linarith
