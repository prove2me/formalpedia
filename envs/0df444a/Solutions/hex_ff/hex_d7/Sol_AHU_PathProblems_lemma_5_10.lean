-- Prove2me | solution 1 for AHU.PathProblems.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:55:52.996563+00:00
-- url     : https://prove2.me/submissions/8f77314d-15c5-42ca-b066-21545e8ae00f

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_e1.hex_be.Def_AHU_PathProblems_MatrixCSum

namespace AHU.PathProblems

universe u

theorem lemma_5_10 {S : Type u} [Semiring S] [CountableSum S] (hS : IsClosedSemiring S)
    (n : ℕ) : IsClosedSemiring (Matrix (Fin n) (Fin n) S) := by
  have swap : ∀ {ι : Type} [Countable ι] (g : ι → Fin n → S),
      csum (fun k => ∑ t, g k t) = ∑ t, csum (fun k => g k t) := by
    intro ι _ g
    calc csum (fun k => ∑ t, g k t)
        = csum (fun k => csum (fun t => g k t)) := by
          congr 1
          funext k
          exact (hS.csum_fintype _).symm
      _ = csum (fun p : Σ k, Fin n => g p.1 p.2) := by
          symm
          exact hS.csum_sigma _
      _ = csum (fun q : Σ t : Fin n, ι => g q.2 q.1) := by
          exact hS.csum_comp_surjective (fun q : Σ t : Fin n, ι => g q.2 q.1)
            (fun p : Σ k, Fin n => (⟨p.2, p.1⟩ : Σ t : Fin n, ι))
            (fun q => ⟨⟨q.2, q.1⟩, rfl⟩)
      _ = csum (fun t => csum (fun k => g k t)) := hS.csum_sigma _
      _ = ∑ t, csum (fun k => g k t) := hS.csum_fintype _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    ext i j
    show A i j + A i j = A i j
    exact hS.add_idem _
  · intro ι _ f
    ext i j
    simp only [Matrix.sum_apply]
    show csum (fun k => f k i j) = ∑ x, f x i j
    exact hS.csum_fintype _
  · intro ι κ _ _ f g hg
    ext i j
    show csum (fun t => f (g t) i j) = csum (fun k => f k i j)
    exact hS.csum_comp_surjective (fun k => f k i j) g hg
  · intro J K _ _ f
    ext i j
    show csum (fun p : Σ a, K a => f p i j) = csum (fun a => csum (fun k => f ⟨a, k⟩ i j))
    exact hS.csum_sigma _
  · intro ι _ A F
    ext i j
    simp only [Matrix.mul_apply]
    show (∑ t, A i t * csum (fun k => F k t j)) = csum (fun k => ∑ t, A i t * F k t j)
    calc (∑ t, A i t * csum (fun k => F k t j))
        = ∑ t, csum (fun k => A i t * F k t j) :=
          Finset.sum_congr rfl (fun t _ => hS.mul_csum _ _)
      _ = csum (fun k => ∑ t, A i t * F k t j) := (swap _).symm
  · intro ι _ F A
    ext i j
    simp only [Matrix.mul_apply]
    show (∑ t, csum (fun k => F k i t) * A t j) = csum (fun k => ∑ t, F k i t * A t j)
    calc (∑ t, csum (fun k => F k i t) * A t j)
        = ∑ t, csum (fun k => F k i t * A t j) :=
          Finset.sum_congr rfl (fun t _ => hS.csum_mul _ _)
      _ = csum (fun k => ∑ t, F k i t * A t j) := (swap _).symm

end AHU.PathProblems

universe u

theorem solution {S : Type u} [Semiring S] [AHU.PathProblems.CountableSum S]
    (hS : AHU.PathProblems.IsClosedSemiring S)
    (n : ℕ) : AHU.PathProblems.IsClosedSemiring (Matrix (Fin n) (Fin n) S) :=
  AHU.PathProblems.lemma_5_10 hS n
