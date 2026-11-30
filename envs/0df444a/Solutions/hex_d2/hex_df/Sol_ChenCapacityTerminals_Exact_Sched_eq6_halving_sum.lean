-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.eq6_halving_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:19:21.085157+00:00
-- url     : https://prove2.me/submissions/103096b8-d08a-4cdc-a028-5075c072fa0b

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (((range k).sum fun i => ⌈Real.sqrt n⌉₊ / 2 ^ i : ℕ) : ℝ) ≤ 2 * ⌈Real.sqrt n⌉₊ ∧
    (n : ℝ) / ⌈Real.sqrt n⌉₊ + ⌈Real.sqrt n⌉₊ ≤ 3 * Real.sqrt n ∧
    M * ((n : ℝ) / ⌈Real.sqrt n⌉₊ + (((range k).sum fun i => ⌈Real.sqrt n⌉₊ / 2 ^ i : ℕ) : ℝ)) ≤
      5 * M * Real.sqrt n := by
  set d := ⌈Real.sqrt n⌉₊ with hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
  have hsd : Real.sqrt n ≤ d := Nat.le_ceil _
  have hds : (d : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hd0 : (0:ℝ) < d := by linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  -- part 1
  have p1 : (((range k).sum fun i => d / 2 ^ i : ℕ) : ℝ) ≤ 2 * d := by
    rw [Nat.cast_sum]
    have h1 : ∀ i ∈ range k, (((d / 2 ^ i : ℕ)) : ℝ) ≤ (d : ℝ) * (1 / 2) ^ i := by
      intro i _
      have := (Nat.cast_div_le (m := d) (n := 2 ^ i) : ((d / 2 ^ i : ℕ) : ℝ) ≤ d / (2 ^ i : ℕ))
      calc ((d / 2 ^ i : ℕ) : ℝ) ≤ (d : ℝ) / ((2 ^ i : ℕ) : ℝ) := this
        _ = (d : ℝ) * (1 / 2) ^ i := by push_cast; rw [one_div_pow, mul_one_div]
    calc ((range k).sum fun i => ((d / 2 ^ i : ℕ) : ℝ)) ≤ (range k).sum fun i => (d : ℝ) * (1 / 2) ^ i :=
          sum_le_sum h1
      _ = d * (range k).sum (fun i => ((1:ℝ) / 2) ^ i) := by rw [mul_sum]
      _ ≤ d * 2 := by
          gcongr
          have := sum_geometric_two_le k
          simpa using this
      _ = 2 * d := by ring
  -- part 2
  have hnd : (n : ℝ) / d ≤ Real.sqrt n := by
    rw [div_le_iff₀ hd0]; nlinarith
  have p2 : (n : ℝ) / d + d ≤ 3 * Real.sqrt n := by linarith
  refine ⟨p1, p2, ?_⟩
  have : (n : ℝ) / d + (((range k).sum fun i => d / 2 ^ i : ℕ) : ℝ) ≤ 5 * Real.sqrt n := by
    linarith
  calc M * ((n : ℝ) / d + (((range k).sum fun i => d / 2 ^ i : ℕ) : ℝ)) ≤ M * (5 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left this hM
    _ = 5 * M * Real.sqrt n := by ring
