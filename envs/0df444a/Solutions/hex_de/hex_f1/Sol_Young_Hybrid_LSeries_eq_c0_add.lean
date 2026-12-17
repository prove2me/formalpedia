-- Prove2me | solution 1 for Young.Hybrid.LSeries_eq_c0_add
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:41.659296+00:00
-- url     : https://prove2.me/submissions/a2403c60-e38e-4040-a4c4-0f01a1feaa6c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/





theorem norm_npow (s : ℂ) (hs : s.re ≠ 0) (n : ℕ) : ‖npow s n‖ = (n : ℝ) ^ (-s.re) := by
  rw [npow, norm_natCast_cpow_of_re_ne_zero n (by simpa using hs), neg_re]

theorem summable_mul_npow {a : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) {s : ℂ} (hs : 1 < s.re)
    (j : ℕ) : Summable fun n ↦ a n * npow s (n + j) := by
  have hg : Summable fun n : ℕ ↦ M * (((n + j : ℕ) : ℝ) ^ (-s.re)) :=
    ((summable_nat_add_iff j).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left M
  refine Summable.of_norm_bounded hg fun n ↦ ?_
  rw [norm_mul, norm_npow s (by linarith)]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

variable {f : ℕ → ℂ}

theorem pT_zero (N : ℕ) : pT f N 0 = 0 := by simp [pT]

theorem pT_succ (N n : ℕ) : pT f N (n + 1) = pT f N n + (pS f (n + 1) - pc0 f N) := by
  rw [pT, pT, sum_range_succ]

theorem pS_succ (n : ℕ) : pS f (n + 1) = pS f n + f (n + 1) := by
  simp [pS, sum_range_succ]



theorem f_succ_eq (N m : ℕ) :
    f (m + 1) = pT f N (m + 1) - 2 * pT f N m + pT' f N m + (if m = 0 then pc0 f N else 0) := by
  rcases m with _ | k
  · simp [pT', pT_succ, pT_zero, pS]
  · simp only [pT', add_eq_zero, one_ne_zero, and_false, if_false, add_zero]
    have h1 := pT_succ (f := f) N (k + 1)
    have h2 := pT_succ (f := f) N k
    have h3 := pS_succ (f := f) (k + 1)
    linear_combination -h3 - h1 + h2



/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- **The second summation by parts**: if `f` and `T` are bounded and `Re s > 1`, then
`Σ f(n) n^{-s} = c₀ + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})`. -/
theorem solution {N : ℕ} {Mf MT : ℝ} (hf : ∀ n, ‖f n‖ ≤ Mf)
    (hT : ∀ n, ‖pT f N n‖ ≤ MT) {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = pc0 f N + ∑' n, pT f N n * dd s n := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hT' : ∀ m, ‖pT' f N m‖ ≤ MT := by
    intro m; rcases m with _ | k
    · simpa [pT'] using (norm_nonneg _).trans (hT 0)
    · exact hT k
  -- the `L`-series as a sum over `m + 1`
  have hsum : Summable (LSeries.term f s) := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hf n) hs
  have hL : LSeries f s = ∑' m, f (m + 1) * npow s (m + 1) := by
    rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    congr 1; ext m
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), npow, cpow_neg, div_eq_mul_inv]
  rw [hL]
  simp_rw [f_succ_eq (f := f) N]
  have sA := summable_mul_npow (a := fun m ↦ pT f N (m + 1)) (fun m ↦ hT (m + 1)) hs 1
  have sB := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 1
  have sC := summable_mul_npow (a := fun m ↦ pT' f N m) hT' hs 1
  have sD : Summable fun m : ℕ ↦ (if m = 0 then pc0 f N else 0) * npow s (m + 1) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    rw [Finset.mem_singleton] at hm; simp [hm]
  have e1 : ∀ m : ℕ, (pT f N (m + 1) - 2 * pT f N m + pT' f N m +
      (if m = 0 then pc0 f N else 0)) * npow s (m + 1) =
      pT f N (m + 1) * npow s (m + 1) - 2 * (pT f N m * npow s (m + 1)) +
        pT' f N m * npow s (m + 1) + (if m = 0 then pc0 f N else 0) * npow s (m + 1) := by
    intro m; ring
  simp_rw [e1]
  rw [((sA.sub (sB.mul_left 2)).add sC).tsum_add sD, (sA.sub (sB.mul_left 2)).tsum_add sC,
    sA.tsum_sub (sB.mul_left 2), tsum_mul_left]
  have hD : ∑' m : ℕ, (if m = 0 then pc0 f N else 0) * npow s (m + 1) = pc0 f N := by
    rw [tsum_eq_single 0 fun m hm ↦ by simp [hm]]
    simp [npow]
  -- shift the `C`-series
  have hC : ∑' m, pT' f N m * npow s (m + 1) = ∑' k, pT f N k * npow s (k + 2) := by
    rw [sC.tsum_eq_zero_add]
    simp [pT']
  -- shift the `A`-series
  have sA0 := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 0
  simp only [add_zero] at sA0
  have hA : ∑' m, pT f N (m + 1) * npow s (m + 1) = ∑' n, pT f N n * npow s n := by
    rw [sA0.tsum_eq_zero_add]
    simp [pT_zero]
  rw [hD, hC, hA]
  have sC2 := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 2
  have e2 : ∀ n, pT f N n * dd s n =
      pT f N n * npow s n - 2 * (pT f N n * npow s (n + 1)) + pT f N n * npow s (n + 2) := by
    intro n; simp only [dd]; ring
  simp_rw [e2]
  rw [(sA0.sub (sB.mul_left 2)).tsum_add sC2, sA0.tsum_sub (sB.mul_left 2), tsum_mul_left]
  ring
