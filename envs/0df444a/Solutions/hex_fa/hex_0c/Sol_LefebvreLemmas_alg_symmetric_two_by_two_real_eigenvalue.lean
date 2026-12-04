-- Prove2me | solution 1 for LefebvreLemmas.alg_symmetric_two_by_two_real_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:46:55.404122+00:00
-- url     : https://prove2.me/submissions/838da3fa-81ab-4e3e-8d2a-437cc072ace8

import Mathlib

set_option autoImplicit false
theorem solution (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.transpose = A) :
    ∃ μ : ℝ, (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have hs : A 1 0 = A 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hA
  let D := (A 0 0 - A 1 1)^2 + 4 * (A 0 1)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(A 0 0 + A 1 1 + Real.sqrt D) / 2, ?_⟩
  simp [Matrix.det_fin_two, Matrix.one_apply, hs]
  <;> nlinarith [Real.sq_sqrt hD, show D = (A 0 0 - A 1 1)^2 + 4 * (A 0 1)^2 from rfl]
