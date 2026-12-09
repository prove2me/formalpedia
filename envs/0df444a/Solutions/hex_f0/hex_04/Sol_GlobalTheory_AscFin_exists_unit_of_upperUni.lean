-- Prove2me | solution 1 for GlobalTheory.AscFin.exists_unit_of_upperUni
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:29:57.344596+00:00
-- url     : https://prove2.me/submissions/39e6e47e-bffc-44c3-8860-aeff777fc943

import Mathlib
set_option autoImplicit false

theorem solution {A : Type} [CommRing A] {ρ : ℕ} {M : Matrix (Fin ρ) (Fin ρ) A}
    (h : ∀ i j : Fin ρ, (j < i → M i j = 0) ∧ M i i = 1) :
    ∃ v : GL (Fin ρ) A, v.val = M ∧ (v⁻¹).val = M.adjugate := by
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun i j hij => (h i j).1 hij)]
    simp [fun i => (h i i).2]
  refine ⟨⟨M, M.adjugate, ?_, ?_⟩, rfl, rfl⟩
  · rw [Matrix.mul_adjugate, hdet, one_smul]
  · rw [Matrix.adjugate_mul, hdet, one_smul]
