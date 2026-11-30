-- Prove2me | solution 1 for IDPDilation.lemma_14_part_sums
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:53.19513+00:00
-- url     : https://prove2.me/submissions/d4117b29-799c-4f72-85c7-e32a799f69ab

import Mathlib

theorem solution {t r s ℓ k : ℕ} (C : Matrix (Fin t) (Fin r) ℤ) (D : Matrix (Fin t) (Fin s) ℤ)
    (N : ℕ) (b : Fin t → ℤ) (w : Fin ℓ → Fin r → ℤ) (y : Fin ℓ → Fin s → ℤ)
    (hsol : ∀ l, Matrix.mulVec C (w l) + Matrix.mulVec D (y l) = (N : ℤ) • b) (g : Fin ℓ → Fin k) :
    (∀ j, Matrix.mulVec C (∑ l ∈ Finset.univ.filter (fun l => g l = j), w l) +
        Matrix.mulVec D (∑ l ∈ Finset.univ.filter (fun l => g l = j), y l) =
        (((Finset.univ.filter (fun l => g l = j)).card * N : ℕ) : ℤ) • b) ∧
    (∑ j, ∑ l ∈ Finset.univ.filter (fun l => g l = j), w l) = ∑ l, w l ∧
    (∑ j, ∑ l ∈ Finset.univ.filter (fun l => g l = j), y l) = ∑ l, y l := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun l _ => hsol l), Finset.sum_const]
    push_cast
    rw [mul_smul, natCast_zsmul]
    simp
  · exact Finset.sum_fiberwise Finset.univ g w
  · exact Finset.sum_fiberwise Finset.univ g y
