-- Prove2me | solution 2 for LefebvreLemmas.alg_two_by_two_nilpotent_sq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:23.443516+00:00
-- url     : https://prove2.me/submissions/51cace6c-a7f4-4372-8ff3-eb6e8a446e3e

import Mathlib

set_option autoImplicit false

theorem solution {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ) (hk : A ^ k = 0) :
    A * A = 0 := by
  rcases k with _ | k
  · simp at hk
  have ch : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have hdet : A.det = 0 := by
    have e := congrArg Matrix.det hk
    rw [Matrix.det_pow, Matrix.det_zero] at e
    exact pow_eq_zero_iff (Nat.succ_ne_zero k) |>.mp e
  rw [hdet, zero_smul, sub_zero] at ch
  have hpow : ∀ m : ℕ, A ^ (m + 1) = A.trace ^ m • A := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.smul_mul, ch, smul_smul, ← pow_succ]
  rw [hpow k] at hk
  rcases smul_eq_zero.mp hk with ht | hA
  · have ht0 : A.trace = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp at ht
      · exact (pow_eq_zero_iff hk0).mp ht
    rw [ch, ht0, zero_smul]
  · rw [hA, Matrix.zero_mul]
