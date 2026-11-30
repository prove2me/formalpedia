-- Prove2me | solution 1 for MathlibGap.sq_le_of_pow_four_eq_of_even
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T23:48:52.956145+00:00
-- url     : https://prove2.me/submissions/fab3d690-a47f-4442-8a9f-4baf8fd7f2dd

import Mathlib
import Theorems.hex_5d.hex_3c.Thm_MathlibGap_chebyshev_T_eval_ne_sq_of_even

/-!
If `x ^ 4 = D * y ^ 2 + 1` then `(x ^ 2, y)` is a power of the fundamental solution `(a, b)` of the Pell equation,
so `x ^ 2 = T_n(a)`. For even `x` this forces `n = 1`.
-/

open Polynomial Polynomial.Chebyshev

namespace SqCheb

noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_zero (a : ℤ) : tr a 0 = 1 := by simp [tr]
lemma tr_one (a : ℤ) : tr a 1 = a := by simp [tr]
lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by simp [tr, T_neg]
lemma tr_product (a m n : ℤ) : 2 * tr a m * tr a n = tr a (m + n) + tr a (m - n) := by
  simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m n)
lemma tr_step (a n : ℤ) : tr a (n + 2) = 2 * a * tr a (n + 1) - tr a n := by
  have := tr_product a (n + 1) 1
  rw [tr_one, show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring] at this
  linarith

theorem tr_even_square {a : ℤ} (ha : 1 < a) {n : ℕ} (hn : 1 < n) {x : ℤ} (hx : Even x) : tr a n ≠ x ^ 2 :=
  MathlibGap.chebyshev_T_eval_ne_sq_of_even a ha n hn x hx

/-- `x`-coordinate of `a ^ n` is `T_n(a.x)`. Adapted from `pell_trace` by AlexTAC/Alewawa
(Erdos364 strong R1.H3.R1.H1.R1.H3.R1.H1.R1). -/
lemma pell_trace {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) : (a ^ n).x = tr a.x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tr_zero]
  | one => simp [tr_one]
  | more k hk hnext =>
    have hs := tr_step a.x k
    rw [show ((k + 2 : ℕ) : ℤ) = k + 2 by push_cast; ring, hs]
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, ← hk, ← hnext]
    have first : (a ^ (k + 1)).x = (a ^ k).x * a.x + d * ((a ^ k).y * a.y) := by
      rw [pow_succ, Pell.Solution₁.x_mul]
    have hstep : (a ^ (k + 2)).x =
        (a ^ (k + 1)).x * a.x + d * (((a ^ k).x * a.y + (a ^ k).y * a.x) * a.y) := by
      rw [pow_succ, Pell.Solution₁.x_mul, pow_succ a k, Pell.Solution₁.x_mul,
        Pell.Solution₁.y_mul]
    rw [hstep, first]
    linear_combination -(a ^ k).x * a.prop

/-- If `x` is even and `(x ^ 2, y)` solves `X ^ 2 - D Y ^ 2 = 1` with `y > 0`, then `x ^ 2` is the
`x`-coordinate of the fundamental solution: every positive solution has `r ≥ x ^ 2`. -/
theorem even_pell (D x y : ℕ) (hD : ¬ IsSquare D) (hx : Even x) (hy : 0 < y)
    (h : x ^ 4 = D * y ^ 2 + 1) :
    ∀ r s : ℕ, 0 < s → r ^ 2 = D * s ^ 2 + 1 → x ^ 2 ≤ r := by
  intro r s hs hr
  have hD' : ¬ IsSquare (D : ℤ) := by
    rwa [Int.isSquare_natCast_iff]
  have hD0 : (0 : ℤ) < D := by
    have : D ≠ 0 := by rintro rfl; exact hD ⟨0, rfl⟩
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare hD0 hD'
  let z : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk ((x : ℤ) ^ 2) y (by
    have : ((x ^ 4 : ℕ) : ℤ) = ((D * y ^ 2 + 1 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith)
  have hxpos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp at h
    · exact h0
  have hz : z = a₁ := by
    obtain ⟨n, hn⟩ := ha₁.eq_pow_of_nonneg (a := z)
      (by show 0 < (x : ℤ) ^ 2; positivity) (by show (0 : ℤ) ≤ y; positivity)
    rcases n with _ | _ | n
    · exfalso
      have := congrArg Pell.Solution₁.y hn
      simp [z] at this
      omega
    · simpa using hn
    · exfalso
      have hxn := congrArg Pell.Solution₁.x hn
      rw [pell_trace] at hxn
      exact tr_even_square ha₁.1 (n := n + 2) (by omega) (by exact_mod_cast hx.natCast) (by
        rw [← hxn]; rfl)
  have hzx : a₁.x = (x : ℤ) ^ 2 := by rw [← hz]; rfl
  have hr1 : 1 < (r : ℤ) := by
    have : (D : ℤ) * s ^ 2 ≥ 1 := by
      have : (1 : ℤ) ≤ D := hD0
      have : (1 : ℤ) ≤ s := by exact_mod_cast hs
      nlinarith
    have hr' : (r : ℤ) ^ 2 = D * s ^ 2 + 1 := by exact_mod_cast hr
    nlinarith [sq_nonneg ((r : ℤ) - 1)]
  let w : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk r s (by
    have : ((r ^ 2 : ℕ) : ℤ) = ((D * s ^ 2 + 1 : ℕ) : ℤ) := by rw [hr]
    push_cast at this
    linarith)
  have := ha₁.x_le_x (a := w) hr1
  rw [hzx] at this
  have hw : w.x = r := rfl
  rw [hw] at this
  exact_mod_cast this

end SqCheb

theorem solution (D x y : ℕ) (hD : ¬ IsSquare D) (hx : Even x) (hy : 0 < y)
    (h : x ^ 4 = D * y ^ 2 + 1) (r s : ℕ) (hs : 0 < s) (hrs : r ^ 2 = D * s ^ 2 + 1) :
    x ^ 2 ≤ r :=
  SqCheb.even_pell D x y hD hx hy h r s hs hrs
