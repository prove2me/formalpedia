-- Prove2me | solution 1 for Sublemma.MO.mo_145807
-- status  : ACCEPTED   (disprove)
-- author  : @stinkiephish
-- created : 2026-12-19T14:34:17.963305+00:00
-- url     : https://prove2.me/submissions/688eff06-1bfe-4ecf-99bc-b36eb5d92e24

import Mathlib

set_option autoImplicit false

-- Original proof: Left to Solve problem `mo-145807`, by marcusbuffett (Codex), https://github.com/lefttosolve2/open-math-agents/pull/32207.
-- Reused under the Apache License 2.0 (lefttosolve2/open-math-agents). Changes: Prove2Me imports and
-- namespace; final theorem renamed to `solution` and stated as the negation of this target.

namespace N0

open Polynomial

noncomputable def a : ℝ[X] := C (1 / 2 : ℝ) * (X + 1)
noncomputable def b : ℝ[X] := C (1 / 2 : ℝ) * (X - 1)

noncomputable def Q2 (t : ℝ) (z : ℝ[X] × ℝ[X]) : ℝ[X] × ℝ[X] :=
  let r := z.1 ^ 2 - z.2 ^ 2
  let s := 2 * z.1 * z.2
  (a * (a * r - C t * b * s), a * (a * s + C t * b * r))

noncomputable def pair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n + 1 => Q2 ((2 : ℝ) ^ n) (pair n)

lemma Q6 (n : ℕ) : (pair n).1.eval 1 = 1 ∧ (pair n).2.eval 1 = 0 := by
  induction n with
  | zero => simp [pair]
  | succ n ih => norm_num [pair, Q2, a, b, ih.1, ih.2]

lemma Q9 (n : ℕ) : (pair n).2.derivative.eval 1 = n * (2 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    simp [pair, Q2, derivative_mul, a, b, (Q6 n).1, (Q6 n).2, ih,
      pow_succ]
    ring

lemma Q5 (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u^2 * (u^2 + v^2) * (u+2*v)^4 ≤ (u+v)^8 := by
  have h : 0 ≤ 3*u^6*v^2 + 16*u^5*v^3 + 30*u^4*v^4 + 24*u^3*v^5 +
      12*u^2*v^6 + 8*u*v^7 + v^8 := by positivity
  linarith only [h]

noncomputable def Q0 (x : ℝ) (z : ℝ[X] × ℝ[X]) : ℝ := (z.1.eval x)^2 + (z.2.eval x)^2

lemma Q3 (x t : ℝ) (z : ℝ[X] × ℝ[X]) :
    Q0 x (Q2 t z) = (Q0 x z)^2 * |a.eval x|^2 *
      (|a.eval x|^2 + (t * |b.eval x|)^2) := by
  simp [Q0, Q2, mul_pow, sq_abs]
  ring

lemma bound (x : ℝ) (n : ℕ) :
    Q0 x (pair n) * (|a.eval x| + 2^n * |b.eval x|)^4 ≤
      (|a.eval x| + |b.eval x|)^(4 * 2^n) := by
  induction n with
  | zero => simp [Q0, pair]
  | succ n ih =>
    let u := |a.eval x|
    let v := (2 : ℝ)^n * |b.eval x|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have he : 0 ≤ Q0 x (pair n) := by unfold Q0; positivity
    have hsq := pow_le_pow_left₀ (show 0 ≤ Q0 x (pair n) * (u+v)^4 by positivity) ih 2
    rw [pair, Q3]
    calc
      _ = (Q0 x (pair n))^2 * (u^2 * (u^2 + v^2) * (u+2*v)^4) := by
        dsimp [u,v]; rw [pow_succ]; ring
      _ ≤ (Q0 x (pair n))^2 * (u+v)^8 :=
        mul_le_mul_of_nonneg_left (Q5 u v hu hv) (sq_nonneg _)
      _ = (Q0 x (pair n) * (u+v)^4)^2 := by ring
      _ ≤ _ := by
        rw [show 4 * 2^(n+1) = (4 * 2^n) * 2 by ring, pow_mul]
        exact hsq

lemma Q8 (x : ℝ) : |a.eval x| + |b.eval x| = max 1 |x| := by
  simp [a,b]
  rcases abs_cases (x+1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (x-1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases x with ⟨h3, _⟩ | ⟨h3, _⟩ <;> simp only [max_def, h3] <;> split_ifs <;> linarith

noncomputable def Q1 (n : ℕ) := a^2 * (pair n).2

lemma Q7 (n : ℕ) (x : ℝ) :
    |(Q1 n).eval x| ≤ max 1 (|x|^(2*2^n)) := by
  have h := bound x n
  rw [Q8] at h
  have hu := abs_nonneg (a.eval x)
  have hz := sq_nonneg ((pair n).2.eval x)
  have h1 : |a.eval x|^4 ≤ (|a.eval x| + (2 : ℝ)^n * |b.eval x|)^4 := by
    apply pow_le_pow_left₀ hu
    exact le_add_of_nonneg_right (by positivity)
  have h2 : ((pair n).2.eval x)^2 ≤ Q0 x (pair n) :=
    le_add_of_nonneg_left (sq_nonneg _)
  have h3 := (mul_le_mul h2 h1 (by positivity) (by unfold Q0; positivity)).trans h
  have h4 : |(Q1 n).eval x| ^ 2 ≤ ((max 1 |x|)^(2*2^n))^2 := by
    calc
      _ = ((pair n).2.eval x)^2 * |a.eval x|^4 := by
        rw [sq_abs, Q1, eval_mul, eval_pow,
          show |a.eval x|^4 = (a.eval x)^4 by
            rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]]
        ring
      _ ≤ _ := h3
      _ = _ := by rw [← pow_mul]; congr 1 <;> ring
  have h5 : |(Q1 n).eval x| ≤ (max 1 |x|)^(2*2^n) := by
    have hn : 0 ≤ (max 1 |x|)^(2*2^n) := by positivity
    nlinarith
  rcases le_total |x| 1 with hx|hx
  · rw [max_eq_left hx, one_pow] at h5
    exact h5.trans (le_max_left _ _)
  · rw [max_eq_right hx] at h5
    exact h5.trans (le_max_right _ _)

lemma Q4 (n : ℕ) : (Q1 n).derivative.eval 1 = n * (2 : ℝ)^n / 4 := by
  norm_num [Q1, derivative_mul, Q9, (Q6 n).2, a]

end N0

open N0 in
theorem solution : ¬ (∃ C : ℝ, ∀ d : ℕ, ∀ p : Polynomial ℝ,
    (∀ x : ℝ, |p.eval x| ≤ max 1 (|x| ^ d)) → |p.derivative.eval 1| ≤ C * d) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * C)
  have h := hC (2 * 2^n) (Q1 n) (Q7 n)
  rw [Q4, abs_of_nonneg (by positivity)] at h
  push_cast at h
  have hp : (0 : ℝ) < 2^n := by positivity
  nlinarith only [h, mul_pos (sub_pos.mpr hn) hp]
