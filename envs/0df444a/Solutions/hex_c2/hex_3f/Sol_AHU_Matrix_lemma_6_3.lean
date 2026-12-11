-- Prove2me | solution 1 for AHU.Matrix.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:47:27.828645+00:00
-- url     : https://prove2.me/submissions/217e482d-f526-487f-a776-f708b17dff32

import Mathlib
import Definitions.hex_fd.hex_35.Def_AHU_Matrix_IsUpperTriangular

namespace AHU.Matrix

theorem lemma_6_3 {K : Type*} [Field K] {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) K)
    (hA : IsUpperTriangular A ∨ IsLowerTriangular A) :
    A.det = ∏ i : Fin n, A i i ∧ (A.det ≠ 0 ↔ ∀ i : Fin n, A i i ≠ 0) := by
  have hdet : A.det = ∏ i : Fin n, A i i := by
    cases hA with
    | inl h =>
      apply Matrix.det_of_isUpperTriangular
      intro i j hij
      exact h i j hij
    | inr h =>
      apply Matrix.det_of_isLowerTriangular
      intro i j hij
      exact h i j hij
  refine ⟨hdet, ?_⟩
  rw [hdet, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]

end AHU.Matrix

theorem solution {K : Type*} [Field K] {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) K)
    (hA : AHU.Matrix.IsUpperTriangular A ∨ AHU.Matrix.IsLowerTriangular A) :
    A.det = ∏ i : Fin n, A i i ∧ (A.det ≠ 0 ↔ ∀ i : Fin n, A i i ≠ 0) :=
  AHU.Matrix.lemma_6_3 A hA
