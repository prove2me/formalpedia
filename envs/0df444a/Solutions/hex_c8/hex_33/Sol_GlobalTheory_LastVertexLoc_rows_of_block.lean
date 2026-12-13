-- Prove2me | solution 1 for GlobalTheory.LastVertexLoc.rows_of_block
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:13:40.206347+00:00
-- url     : https://prove2.me/submissions/3ea422fb-8811-4017-8dc2-9efceef044da

import Mathlib

open Matrix

theorem solution {K ι : Type} [Field K] {n a c : ℕ} (fr : Fin a ⊕ Fin c ≃ Fin n) {M : Matrix (Fin n) (Fin n) K}
    {X : Matrix (Fin a) (Fin a) K} (h : M.submatrix fr fr = (fromBlocks X 0 0 1 : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K)) (Z : Matrix (Fin n) ι K) :
    (M * Z).submatrix (fun r => fr (.inl r)) id = X * Z.submatrix (fun r => fr (.inl r)) id ∧
      ∀ p s, (M * Z) (fr (.inr p)) s = Z (fr (.inr p)) s := by
  have hM : ∀ x y, M (fr x) (fr y) = (fromBlocks X 0 0 1 : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K) x y :=
    fun x y => by rw [← h]; rfl
  have key : ∀ x s, (M * Z) (fr x) s =
      ∑ y, (fromBlocks X 0 0 1 : Matrix (Fin a ⊕ Fin c) (Fin a ⊕ Fin c) K) x y * Z (fr y) s := by
    intro x s
    rw [Matrix.mul_apply]
    exact (Fintype.sum_equiv fr _ _ (fun y => by rw [hM])).symm
  refine ⟨?_, ?_⟩
  · ext r s
    simp only [Matrix.submatrix_apply, id, key, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp
  · intro p s
    rw [key]
    simp [Fintype.sum_sum_type, Matrix.one_apply]
