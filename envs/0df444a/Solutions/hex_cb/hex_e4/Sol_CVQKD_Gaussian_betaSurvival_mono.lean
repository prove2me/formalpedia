-- Prove2me | solution 1 for CVQKD.Gaussian.betaSurvival_mono
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:03.444226+00:00
-- url     : https://prove2.me/submissions/d697b652-1295-4edf-81bd-261128037ba5

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Theorems.hex_57.hex_1d.Thm_CVQKD_Gaussian_betaIntegral_eq_inv

noncomputable section

section
open MeasureTheory Set Polynomial
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem cumulative_derivative (N j : ℕ) :
    (cumulativePolynomial N j).derivative =
      -(N : ℝ[X]) * bernsteinPolynomial ℝ (N - 1) j := by
  induction j with
  | zero => simp [cumulativePolynomial, bernsteinPolynomial.derivative_zero]
  | succ j ih =>
    have h : cumulativePolynomial N (j + 1) =
        cumulativePolynomial N j + bernsteinPolynomial ℝ N (j + 1) := by
      simp only [cumulativePolynomial, Finset.sum_range_succ]
    rw [h, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

private theorem cumulative_eval_one (N j : ℕ) (hj : j < N) :
    (cumulativePolynomial N j).eval 1 = 0 := by
  simp only [cumulativePolynomial, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro r hr
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp [bernsteinPolynomial.eval_at_1, ne_of_lt (hrj.trans_lt hj)]

private theorem cumulative_hasDerivAt {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (cumulativePolynomial (n + j - 3) j).eval t)
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) * betaDensity n j t) t := by
  have h1 : n + j - 3 - 1 = n + j - 4 := by omega
  have h2 : n + j - 4 - j = n - 4 := by omega
  have hp := (cumulativePolynomial (n + j - 3) j).hasDerivAt t
  simp only [cumulative_derivative, eval_mul, eval_neg, eval_natCast, bernsteinPolynomial,
    eval_pow, eval_X, eval_sub, eval_one, h1, h2] at hp
  convert! hp using 1
  simp only [betaDensity]
  ring

private theorem coefficient_mul_tail {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η =
      (cumulativePolynomial (n + j - 3) j).eval η := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := η) (b := 1) (fun t _ => cumulative_hasDerivAt hn j t)
    ((intervalIntegrable_betaDensity n j η 1).const_mul
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)))
  rw [cumulative_eval_one _ _ (by omega), zero_sub,
    intervalIntegral.integral_const_mul] at hftc
  change (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η = _ at hftc
  nlinarith

private theorem bernstein_elevate_zero (N : ℕ) :
    bernsteinPolynomial ℝ (N + 1) 0 =
      (1 - X) * bernsteinPolynomial ℝ N 0 := by
  simp only [bernsteinPolynomial, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, one_mul, Nat.sub_zero, pow_succ]
  ring

private theorem bernstein_elevate_succ (N r : ℕ) (hr : r < N) :
    bernsteinPolynomial ℝ (N + 1) (r + 1) =
      X * bernsteinPolynomial ℝ N r + (1 - X) * bernsteinPolynomial ℝ N (r + 1) := by
  have he : N - r = N - (r + 1) + 1 := by omega
  simp only [bernsteinPolynomial, Nat.choose_succ_succ, Nat.cast_add,
    Nat.add_sub_add_right, he, pow_succ]
  ring

private theorem cumulative_succ (N j : ℕ) :
    cumulativePolynomial N (j + 1) =
      cumulativePolynomial N j + bernsteinPolynomial ℝ N (j + 1) := by
  simp only [cumulativePolynomial, Finset.sum_range_succ]

private theorem cumulative_step (N j : ℕ) (hj : j < N) :
    cumulativePolynomial (N + 1) (j + 1) =
      cumulativePolynomial N j + (1 - X) * bernsteinPolynomial ℝ N (j + 1) := by
  induction j with
  | zero =>
    rw [cumulative_succ]
    simp only [cumulativePolynomial, zero_add, Finset.sum_range_one]
    rw [bernstein_elevate_zero, bernstein_elevate_succ N 0 hj]
    ring
  | succ j ih =>
    rw [cumulative_succ (N + 1) (j + 1), ih (by omega),
      bernstein_elevate_succ N (j + 1) hj, cumulative_succ N j]
    ring

private theorem betaSurvival_eq_cumulative {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    betaSurvival n j η = (cumulativePolynomial (n + j - 3) j).eval η := by
  rw [betaSurvival, betaIntegral_eq_inv hn j, div_inv_eq_mul, mul_comm,
    coefficient_mul_tail hn j η]

/-- Integer beta survival increases with its first shape parameter, with no
Gamma coupling or exceptional equal-shape case. -/
private theorem betaSurvival_le_succ {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    betaSurvival n j η ≤ betaSurvival n (j + 1) η := by
  have hN : n + (j + 1) - 3 = (n + j - 3) + 1 := by omega
  rw [betaSurvival_eq_cumulative hn j η, betaSurvival_eq_cumulative hn (j + 1) η,
    hN, cumulative_step (n + j - 3) j (by omega), eval_add, eval_mul]
  apply le_add_of_nonneg_right
  simp only [eval_sub, eval_one, eval_X, bernsteinPolynomial, eval_mul, eval_natCast,
    eval_pow, eval_sub, eval_one, eval_X]
  positivity
end CVQKD.Gaussian
end

open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Monotone (fun j => betaSurvival n j η) := by
  exact monotone_nat_of_le_succ (fun j => betaSurvival_le_succ hn j hη0 hη1)
