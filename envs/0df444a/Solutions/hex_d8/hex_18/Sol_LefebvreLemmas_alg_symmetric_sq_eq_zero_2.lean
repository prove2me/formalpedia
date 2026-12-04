-- Prove2me | solution 2 for LefebvreLemmas.alg_symmetric_sq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:54.445482+00:00
-- url     : https://prove2.me/submissions/29cbd39c-a4b6-4fe2-ad23-9f431b41db08

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] (A : Matrix n n ℝ) (hsym : A.transpose = A)
    (hA : A * A = 0) : A = 0 := by
  have hji : ∀ i j, A j i = A i j := fun i j => by
    simpa using congrFun (congrFun hsym i) j
  have ht : ∑ i, ∑ j, A i j ^ 2 = 0 := by
    have h0 := congrArg Matrix.trace hA
    rw [Matrix.trace_zero] at h0
    rw [← h0]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hji i j]; ring
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).mp ht i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).mp h1 j
    (Finset.mem_univ _)
  simpa using h2
