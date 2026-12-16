-- Prove2me | solution 1 for Sublemma.MO.mo_402575
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:25.393607+00:00
-- url     : https://prove2.me/submissions/638436cb-b67f-44b4-95b4-23019c163378

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Matrix

theorem solution : ∀ r : ℝ, 0 ≤ r → r < 1 →
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1,r; r,1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)]
  K*J = 1 ∧ (∑ i, ∑ j, J i j) = 2/(1+r) ∧ (∑ i, ∑ j, J i j) ≤ 2 := by
  intro r hr0 hr1
  have h1 : (1 - r ^ 2) ≠ 0 := by nlinarith
  have h2 : (1 + r) ≠ 0 := by linarith
  have hs : (1 / (1 - r ^ 2) + -r / (1 - r ^ 2)) + (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2))
      = 2 / (1 + r) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact hs
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hs, div_le_iff₀ (by linarith)]
    linarith
