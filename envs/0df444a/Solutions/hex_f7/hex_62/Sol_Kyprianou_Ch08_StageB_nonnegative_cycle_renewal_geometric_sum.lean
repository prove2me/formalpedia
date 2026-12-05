-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegative_cycle_renewal_geometric_sum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:10:05.5269+00:00
-- url     : https://prove2.me/submissions/7e93fd4a-d556-428f-98f3-6567658db63f

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
open scoped ENNReal

theorem solution (rewards : ℕ → ℝ≥0∞) (r₀ r p₀ p : ℝ≥0∞)
    (hr₀ : r₀ ≠ ⊤) (hr : r ≠ ⊤) (hp₀ : p₀ ≠ ⊤)
    (hp : p < 1 ∨ r = 0)
    (hzero : rewards 0 = r₀)
    (hsucc : ∀ n : ℕ, rewards (n + 1) = p₀ * (p ^ n * r)) :
    (∑' n, rewards n) = r₀ + p₀ * ((1 - p)⁻¹ * r) ∧ (∑' n, rewards n) ≠ ⊤ := by
  have he : (∑' n, rewards n) = r₀ + p₀ * ((1 - p)⁻¹ * r) := by
    rw [tsum_eq_zero_add' ENNReal.summable, hzero]
    simp_rw [hsucc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ⟨he, ?_⟩
  rw [he]
  rcases hp with hp | h
  · have hs : (1 - p)⁻¹ ≠ ⊤ := by
      rw [← ENNReal.tsum_geometric]
      exact (tsum_geometric_lt_top.mpr hp).ne
    exact ENNReal.add_ne_top.mpr ⟨hr₀, ENNReal.mul_ne_top hp₀ (ENNReal.mul_ne_top hs hr)⟩
  · simpa [h] using hr₀
