-- Prove2me | solution 1 for Young.Hybrid.theta_block_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:28.698343+00:00
-- url     : https://prove2.me/submissions/f1863858-fa36-4116-9cf0-cbcbd21690bb

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Mathlib

/-!
# Many primes in `(P, 8P]` not dividing `k`

From Chebyshev's bounds in Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`):
for `P ≥ 2^20`, the primes `p ∈ (P, 8P]` with `p ∤ k` satisfy
`#{p} · log P ≥ (P - log k)/2` (`card_primeBlock_mul_log_ge`).
-/

open Finset Real

namespace Young.Hybrid













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- `θ(8P) - θ(P) ≥ P` for `P ≥ 2^20`. -/
theorem solution {P : ℝ} (hP : 2 ^ 20 ≤ P) :
    P ≤ Chebyshev.theta (8 * P) - Chebyshev.theta P := by
  have hP0 : 0 ≤ P := by linarith
  have h1 := Chebyshev.theta_ge' (x := 8 * P) (by linarith)
  have h2 := Chebyshev.theta_le_log4_mul_x hP0
  set y := 8 * P with hy
  have hy0 : 0 ≤ y := by positivity
  set s := √(√y) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = y := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, Real.sq_sqrt hy0]
  have hs50 : 50 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < 50 ^ 4 := by
      exact pow_lt_pow_left₀ h hs0 (by norm_num)
    nlinarith
  have hspos : 0 < s := by linarith
  have hlogy : log y ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hspos
    push_cast; linarith
  have hlog2y : log (y + 2) ≤ 1 + 4 * s := by
    have : log (y + 2) ≤ log (2 * y) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have := Real.log_two_lt_d9
    linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hsq : √y = s ^ 2 := hs2.symm
  rw [hsq] at h1
  have hlogy0 : 0 ≤ log y := Real.log_nonneg (by linarith)
  have hP' : P = s ^ 4 / 8 := by rw [hs4]; linarith
  rw [hlog4] at h2
  have key : 2 * s ^ 2 * log y ≤ 8 * s ^ 3 := by nlinarith
  have hs3 : 0 ≤ s ^ 3 := by positivity
  nlinarith
