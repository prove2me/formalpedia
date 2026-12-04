-- Prove2me | solution 2 for LefebvreLemmas.alg_periodic_poly_const
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:10.808875+00:00
-- url     : https://prove2.me/submissions/7168281b-d8e9-4be8-90e3-a53e134806e4

import Mathlib

set_option autoImplicit false

theorem solution (p : Polynomial ℝ) (h : ∀ x : ℝ, p.eval (x + 1) = p.eval x) :
    p = Polynomial.C (p.eval 0) := by
  have hn : ∀ n : ℕ, p.eval (n : ℝ) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h, ih]
  have hq : p - Polynomial.C (p.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℝ)))
    · rintro _ ⟨n, rfl⟩
      simp [hn]
    · exact Set.infinite_range_of_injective Nat.cast_injective
  exact sub_eq_zero.mp hq
