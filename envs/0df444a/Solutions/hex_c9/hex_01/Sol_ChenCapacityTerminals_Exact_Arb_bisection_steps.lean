-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.bisection_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:08.063737+00:00
-- url     : https://prove2.me/submissions/03b83f8a-7ab2-43a5-a7ad-e74b21c2dc25

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n a : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : C ≤ (n : ℝ) ^ a) :
    -- (a + 3)⌈log₂ n⌉ + 1 halvings of [0, C] reach width below n^{-3}
    C / 2 ^ ((a + 3) * Nat.clog 2 n + 1) < 1 / (n : ℝ) ^ 3 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have h2 : (n : ℝ) ^ (a + 3) ≤ (2 : ℝ) ^ ((a + 3) * Nat.clog 2 n) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hn0.le hpow _
  have hk : (2 : ℝ) ^ ((a + 3) * Nat.clog 2 n + 1) = 2 * 2 ^ ((a + 3) * Nat.clog 2 n) := by
    rw [pow_succ]; ring
  rw [hk, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hna : (0 : ℝ) < (n : ℝ) ^ a := by positivity
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  calc C * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ a * (n : ℝ) ^ 3 := by gcongr
    _ = (n : ℝ) ^ (a + 3) := by rw [pow_add]
    _ < 2 * (n : ℝ) ^ (a + 3) := by
        have : (0 : ℝ) < (n : ℝ) ^ (a + 3) := by positivity
        linarith
    _ ≤ 1 * (2 * 2 ^ ((a + 3) * Nat.clog 2 n)) := by linarith
