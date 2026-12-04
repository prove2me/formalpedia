-- Prove2me | solution 1 for LefebvreLemmas.alg_periodic_poly_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:35.662677+00:00
-- url     : https://prove2.me/submissions/5af5c357-2277-43f6-baf1-7c78d57a515d

import Mathlib

set_option autoImplicit false
theorem solution (p : Polynomial ℝ) (h : ∀ x : ℝ, p.eval (x + 1) = p.eval x) :
    p = Polynomial.C (p.eval 0) := by
  have hn : ∀ k : ℕ, p.eval (k : ℝ) = p.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ] using (h (k : ℝ)).trans ih
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℝ))).mono
  rintro x ⟨k, rfl⟩
  simpa using hn k
