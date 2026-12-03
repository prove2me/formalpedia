-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P22.rectangle_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:57.501524+00:00
-- url     : https://prove2.me/submissions/6107caf3-4efe-43ea-bda5-88cbc28e53bd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators

private lemma alg_cos_range (t a : ℝ) (l : ℕ) (ht : Real.sin t ≠ 0) :
    (∑ i ∈ Finset.range l, Real.cos (2 * t * (i : ℝ) + a)) =
      Real.sin (t * l) * Real.cos (t * ((l : ℝ) - 1) + a) / Real.sin t := by
  apply (eq_div_iff ht).2
  have h := Real.sin_mul_sum_cos l (2 * t) a
  rw [show 2 * t / 2 = t by ring,
    show (l : ℝ) * (2 * t) / 2 = t * l by ring,
    show ((l : ℝ) - 1) * (2 * t) / 2 + a = t * ((l : ℝ) - 1) + a by ring] at h
  simpa only [mul_comm] using h

private lemma alg_sin_sq_sub (u v : ℝ) :
    Real.sin u ^ 2 - Real.sin v ^ 2 = Real.sin (u + v) * Real.sin (u - v) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination
    (Real.sin v) ^ 2 * Real.sin_sq_add_cos_sq u -
      (Real.sin u) ^ 2 * Real.sin_sq_add_cos_sq v

private lemma alg_sin_sq_rectangle (x a b : ℝ) :
    Real.sin (x + a) ^ 2 + Real.sin (x - b) ^ 2 -
      Real.sin (x + a - b) ^ 2 - Real.sin x ^ 2 =
      2 * Real.sin a * Real.sin b * Real.cos (2 * x + a - b) := by
  calc
    _ = (Real.sin (x + a) ^ 2 - Real.sin (x + a - b) ^ 2) -
        (Real.sin x ^ 2 - Real.sin (x - b) ^ 2) := by ring
    _ = Real.sin ((x + a) + (x + a - b)) * Real.sin ((x + a) - (x + a - b)) -
        Real.sin (x + (x - b)) * Real.sin (x - (x - b)) := by
      rw [alg_sin_sq_sub, alg_sin_sq_sub]
    _ = (Real.sin (2 * x + 2 * a - b) - Real.sin (2 * x - b)) * Real.sin b := by
      rw [show (x + a) + (x + a - b) = 2 * x + 2 * a - b by ring,
        show (x + a) - (x + a - b) = b by ring,
        show x + (x - b) = 2 * x - b by ring,
        show x - (x - b) = b by ring]
      ring
    _ = _ := by
      rw [Real.sin_sub_sin,
        show ((2 * x + 2 * a - b) - (2 * x - b)) / 2 = a by ring,
        show ((2 * x + 2 * a - b) + (2 * x - b)) / 2 = 2 * x + a - b by ring]
      ring

private lemma alg_rectangle_range (t d : ℝ) (lr lc : ℕ) (ht : Real.sin t ≠ 0) :
    (∑ i ∈ Finset.range lr, ∑ j ∈ Finset.range lc,
      Real.cos (2 * t * (d + (i : ℝ) - j))) =
      Real.sin (t * lr) * Real.sin (t * lc) / Real.sin t ^ 2 *
        Real.cos (t * (2 * d + lr - lc)) := by
  have hinner (i : ℕ) :
      (∑ j ∈ Finset.range lc, Real.cos (2 * t * (d + (i : ℝ) - j))) =
        (Real.sin (t * lc) / Real.sin t) *
          Real.cos (2 * t * (i : ℝ) + (2 * t * d - t * ((lc : ℝ) - 1))) := by
    calc
      _ = ∑ j ∈ Finset.range lc,
          Real.cos (2 * t * (j : ℝ) + (-2 * t * (d + i))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show 2 * t * (d + (i : ℝ) - j) =
          -(2 * t * (j : ℝ) + (-2 * t * (d + i))) by ring,
          Real.cos_neg]
      _ = Real.sin (t * lc) *
          Real.cos (t * ((lc : ℝ) - 1) + (-2 * t * (d + i))) / Real.sin t :=
        alg_cos_range t (-2 * t * (d + i)) lc ht
      _ = _ := by
        rw [show t * ((lc : ℝ) - 1) + (-2 * t * (d + i)) =
          -(2 * t * (i : ℝ) + (2 * t * d - t * ((lc : ℝ) - 1))) by ring,
          Real.cos_neg]
        ring
  simp_rw [hinner]
  rw [← Finset.mul_sum,
    alg_cos_range t (2 * t * d - t * ((lc : ℝ) - 1)) lr ht,
    show t * ((lr : ℝ) - 1) + (2 * t * d - t * ((lc : ℝ) - 1)) =
      t * (2 * d + lr - lc) by ring]
  field_simp [ht]
  <;> ring

theorem solution (n k p lr q lc : ℕ) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hkn : k < n) (hr : p + lr ≤ n - 1) (hc : q + lc ≤ n - 1) :
    let t : ℝ := Real.pi * (k : ℝ) / n
    (∑ i ∈ Finset.Ico (p + 1) (p + lr + 1),
      ∑ j ∈ Finset.Ico (q + 1) (q + lc + 1),
        Real.cos (2 * Real.pi * (k : ℝ) / n * ((i : ℝ) - j))) =
      Real.sin (t * lr) * Real.sin (t * lc) / Real.sin t ^ 2 *
        Real.cos (t * (2 * ((p : ℝ) - q) + lr - lc)) ∧
    (∑ i ∈ Finset.Ico (p + 1) (p + lr + 1),
      ∑ j ∈ Finset.Ico (q + 1) (q + lc + 1),
        Real.cos (2 * Real.pi * (k : ℝ) / n * ((i : ℝ) - j))) =
      (Real.sin (t * ((p : ℝ) - q + lr)) ^ 2 +
       Real.sin (t * ((p : ℝ) - q - lc)) ^ 2 -
       Real.sin (t * ((p : ℝ) - q + lr - lc)) ^ 2 -
       Real.sin (t * ((p : ℝ) - q)) ^ 2) / (2 * Real.sin t ^ 2) := by
  dsimp only
  let t : ℝ := Real.pi * (k : ℝ) / n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hknr : (k : ℝ) < n := by exact_mod_cast hkn
  have ht0 : 0 < t := div_pos (mul_pos Real.pi_pos hk0) hn0
  have htpi : t < Real.pi := by
    apply (div_lt_iff₀ hn0).2
    exact mul_lt_mul_of_pos_left hknr Real.pi_pos
  have ht : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)
  have hsum :
      (∑ i ∈ Finset.Ico (p + 1) (p + lr + 1),
        ∑ j ∈ Finset.Ico (q + 1) (q + lc + 1),
          Real.cos (2 * Real.pi * (k : ℝ) / n * ((i : ℝ) - j))) =
        Real.sin (t * lr) * Real.sin (t * lc) / Real.sin t ^ 2 *
          Real.cos (t * (2 * ((p : ℝ) - q) + lr - lc)) := by
    calc
      _ = ∑ i ∈ Finset.range lr, ∑ j ∈ Finset.range lc,
          Real.cos (2 * t * ((p : ℝ) - q + i - j)) := by
        simp_rw [Finset.sum_Ico_eq_sum_range]
        rw [show p + lr + 1 - (p + 1) = lr by omega,
          show q + lc + 1 - (q + 1) = lc by omega]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        push_cast
        dsimp [t]
        ring
      _ = _ := alg_rectangle_range t ((p : ℝ) - q) lr lc ht
  refine ⟨hsum, hsum.trans ?_⟩
  have hrect := alg_sin_sq_rectangle (t * ((p : ℝ) - q)) (t * lr) (t * lc)
  rw [show t * ((p : ℝ) - q) + t * lr = t * ((p : ℝ) - q + lr) by ring,
    show t * ((p : ℝ) - q) - t * lc = t * ((p : ℝ) - q - lc) by ring,
    show t * ((p : ℝ) - q + lr) - t * lc =
      t * ((p : ℝ) - q + lr - lc) by ring,
    show 2 * (t * ((p : ℝ) - q)) + t * lr - t * lc =
      t * (2 * ((p : ℝ) - q) + lr - lc) by ring] at hrect
  rw [hrect]
  change
    Real.sin (t * lr) * Real.sin (t * lc) / Real.sin t ^ 2 *
        Real.cos (t * (2 * ((p : ℝ) - q) + lr - lc)) =
      (2 * Real.sin (t * lr) * Real.sin (t * lc) *
        Real.cos (t * (2 * ((p : ℝ) - q) + lr - lc))) / (2 * Real.sin t ^ 2)
  field_simp [ht]
  <;> ring
