-- Prove2me | solution 1 for Helfgott.etaTwo_expSum_le_trivial_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T22:06:54.984413+00:00
-- url     : https://prove2.me/submissions/583111f7-375e-4eb5-8013-bbe318d28f33

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
set_option maxHeartbeats 2000000
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Topology ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaTwo_nonneg (t : ℝ) : 0 ≤ etaTwo t := by
  unfold etaTwo
  by_cases h : 0 < t
  · rw [if_pos h]; positivity
  · rw [if_neg h]

theorem etaTwo_le (t : ℝ) : etaTwo t ≤ 3 := by
  unfold etaTwo
  by_cases h : 0 < t
  · rw [if_pos h]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmax : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 := by
      refine max_le ?_ hlog2.le
      have := abs_nonneg (Real.log (2 * t)); linarith
    nlinarith [Real.log_two_lt_d9]
  · rw [if_neg h]; norm_num

theorem etaTwo_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : etaTwo t = 0 := by
  unfold etaTwo
  rw [if_pos (by linarith)]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
    have h2 : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
    rw [abs_of_nonneg (by linarith)]
    exact h2
  rw [max_eq_right (by linarith)]
  ring

theorem etaTwo_eq_zero_of_le_quarter {t : ℝ} (h : t ≤ 1 / 4) : etaTwo t = 0 := by
  unfold etaTwo
  by_cases h0 : 0 < t
  · rw [if_pos h0]
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpos : 0 < 2 * t := by linarith
      have h2t : 2 * t ≤ 1 / 2 := by linarith
      have hle : Real.log (2 * t) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hpos h2t
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hhalf] at hle
      rw [abs_of_neg (by linarith)]
      linarith
    rw [max_eq_right (by linarith)]
    ring
  · rw [if_neg h0]

theorem etaTwo_expSum_le_trivial_book (z : ℝ) (hz : 0 < z) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ 17 * z := by
  unfold coordinatedExpSum expSum
  have hs : ∀ n ∉ Finset.range (⌊z⌋₊ + 1),
      ((ArithmeticFunction.vonMangoldt n * etaTwo (n / z) : ℝ) : ℂ) * fourier (n : ℤ) α = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff, Nat.floor_lt hz.le] at hn
    have hge : (1 : ℝ) ≤ (n : ℝ) / z := by
      rw [le_div_iff₀ hz]
      have hzn : z ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn
      simpa using hzn
    rw [etaTwo_eq_zero_of_one_le hge, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [tsum_eq_sum hs]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ Finset.range (⌊z⌋₊ + 1),
      ‖((ArithmeticFunction.vonMangoldt n * etaTwo (n / z) : ℝ) : ℂ) * fourier (n : ℤ) α‖
        ≤ 3 * ArithmeticFunction.vonMangoldt n := by
    intro n _
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (etaTwo_nonneg _))]
    nlinarith [etaTwo_le (n / z), ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have hpsi : ∑ n ∈ Finset.range (⌊z⌋₊ + 1), ArithmeticFunction.vonMangoldt n = Chebyshev.psi z := by
    have e : Finset.range (⌊z⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊z⌋₊) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rfl
  rw [hpsi]
  have h4 : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have := Chebyshev.psi_le_const_mul_self hz.le
  nlinarith


end Helfgott

open Helfgott

theorem solution (z : ℝ) (hz : 0 < z) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ 17 * z :=
  Helfgott.etaTwo_expSum_le_trivial_book z hz α
