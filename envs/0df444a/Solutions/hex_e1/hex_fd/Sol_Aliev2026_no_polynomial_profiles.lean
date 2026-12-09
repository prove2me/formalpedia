-- Prove2me | solution 1 for Aliev2026.no_polynomial_profiles
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:01:32.063037+00:00
-- url     : https://prove2.me/submissions/bc529242-6d6f-41f3-bca6-d29b7e241e1f

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib

open Polynomial in
theorem solution {m : ℕ} (t : Fin m → ℝ) :
    ¬ Aliev2026.IsRidgeSum t (fun g => ∃ p : Polynomial ℝ, ∀ u, g u = p.eval u) Aliev2026.target := by
  rintro ⟨g, hg, hF⟩
  choose P hP using hg
  have key : ∀ x : Fin 3 → ℝ,
      ∑ k, (P k).coeff 2 * Aliev2026.ridgeArg (t k) x ^ 2 = x 1 ^ 2 := by
    intro x
    have hpoly : ∑ k, (P k).comp (C (Aliev2026.ridgeArg (t k) x) * X) = C (x 1 ^ 2) * X ^ 2 := by
      apply Polynomial.funext
      intro s
      rw [eval_finset_sum]
      simp only [eval_comp, eval_mul, eval_C, eval_X, eval_pow]
      have := hF (s • x)
      simp only [Aliev2026.target, Pi.smul_apply, smul_eq_mul] at this
      have hr : ∀ k, Aliev2026.ridgeArg (t k) (s • x) = Aliev2026.ridgeArg (t k) x * s := by
        intro k; simp only [Aliev2026.ridgeArg, Pi.smul_apply, smul_eq_mul]; ring
      simp only [hr, hP] at this
      rw [← this]; ring
    have := congrArg (fun q => Polynomial.coeff q 2) hpoly
    simp only [finset_sum_coeff, comp_C_mul_X_coeff, coeff_C_mul_X_pow, if_true] at this
    exact this
  have h1 := key ![1, 0, 0]
  have h2 := key ![0, 0, 1]
  have h3 := key ![1, 0, 1]
  have h4 := key ![0, 1, 0]
  simp only [Aliev2026.ridgeArg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero, zero_add] at h1 h2 h3 h4
  have e : ∑ k, (P k).coeff 2 * (1 + t k ^ 2) ^ 2 =
      ∑ k, (P k).coeff 2 * 1 ^ 2 + 2 * ∑ k, (P k).coeff 2 * t k ^ 2 +
        ∑ k, (P k).coeff 2 * (t k ^ 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  norm_num at h1 h2 h3 h4 e
  linarith
