-- Prove2me | solution 1 for Young.Hybrid.card_primeBlock_mul_log_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:30.861055+00:00
-- url     : https://prove2.me/submissions/34e96920-3f5d-49ca-86a1-57be9be928a6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Theorems.hex_29.hex_bd.Thm_Young_Hybrid_mem_primeBlock
import Theorems.hex_ff.hex_12.Thm_Young_Hybrid_theta_block_ge
import Mathlib

/-!
# Many primes in `(P, 8P]` not dividing `k`

From Chebyshev's bounds in Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`):
for `P ≥ 2^20`, the primes `p ∈ (P, 8P]` with `p ∤ k` satisfy
`#{p} · log P ≥ (P - log k)/2` (`card_primeBlock_mul_log_ge`).
-/

open Finset Real

namespace Young.Hybrid







/-- The `θ`-sum over the block `(P, 8P]`. -/
theorem sum_log_block {P : ℝ} (hP : 0 ≤ P) :
    Chebyshev.theta (8 * P) - Chebyshev.theta P =
      ∑ p ∈ (Ioc ⌊P⌋₊ ⌊8 * P⌋₊).filter Nat.Prime, log p := by
  unfold Chebyshev.theta
  have hle : ⌊P⌋₊ ≤ ⌊8 * P⌋₊ := Nat.floor_le_floor (by linarith)
  simp only [sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]
  ring

theorem sum_log_primes_dvd_le {k : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ k) (hk : 1 ≤ k) :
    ∑ p ∈ S, log (p : ℝ) ≤ log k := by
  have hdvd : (∏ p ∈ S, p) ∣ k :=
    Finset.prod_primes_dvd k (fun p hp ↦ (hS p hp).1.prime) (fun p hp ↦ (hS p hp).2)
  have hle : (∏ p ∈ S, p) ≤ k := Nat.le_of_dvd (by omega) hdvd
  rw [← Real.log_prod (fun p hp ↦ by exact_mod_cast (hS p hp).1.ne_zero)]
  have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp ↦ by exact_mod_cast (hS p hp).1.pos
  refine Real.log_le_log hpos ?_
  have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ k := by exact_mod_cast hle
  simpa using this



end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **Many primes in `(P, 8P]` not dividing `k`.** -/
theorem solution {P : ℝ} (hP : 2 ^ 20 ≤ P) {k : ℕ} (hk : 1 ≤ k) :
    (P - log k) / 2 ≤ (primeBlock P k).card * log P := by
  classical
  have hP0 : 0 ≤ P := by linarith
  have h1 := theta_block_ge hP
  rw [sum_log_block hP0] at h1
  set I := Ioc ⌊P⌋₊ ⌊8 * P⌋₊
  have hsplit : ∑ p ∈ I.filter Nat.Prime, log (p : ℝ) =
      ∑ p ∈ I.filter (fun p ↦ p.Prime ∧ p ∣ k), log (p : ℝ) +
        ∑ p ∈ primeBlock P k, log (p : ℝ) := by
    unfold primeBlock
    rw [← sum_filter_add_sum_filter_not (I.filter Nat.Prime) (· ∣ k), filter_filter,
      filter_filter]
  have h2 := sum_log_primes_dvd_le (I.filter (fun p ↦ p.Prime ∧ p ∣ k))
    (fun p hp ↦ (mem_filter.1 hp).2) hk
  have hlog8 : log (8 * P) ≤ 2 * log P := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have h3 : ∑ p ∈ primeBlock P k, log (p : ℝ) ≤ (primeBlock P k).card * (2 * log P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpp, -, hPp, hp8⟩ := mem_primeBlock hP0 hp
    exact (Real.log_le_log (by exact_mod_cast hpp.pos) hp8).trans hlog8
  linarith
