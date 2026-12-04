-- Prove2me | solution 1 for LefebvreLemmas.alg_trace_sq_le_card_mul_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:56.82531+00:00
-- url     : https://prove2.me/submissions/10b10145-b9c5-4a80-bd92-d3098992e6ea

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    A.trace ^ 2 ≤ Fintype.card n * (A * A.transpose).trace := by
  have e : (A * A.transpose).trace = ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have h1 : A.trace ^ 2 ≤ Fintype.card n * ∑ i, A i i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i)
    simpa [Matrix.trace] using this
  have h2 : ∑ i, A i i ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => A i j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc A.trace ^ 2 ≤ Fintype.card n * ∑ i, A i i ^ 2 := h1
    _ ≤ Fintype.card n * ∑ i, ∑ j, A i j ^ 2 := by gcongr
