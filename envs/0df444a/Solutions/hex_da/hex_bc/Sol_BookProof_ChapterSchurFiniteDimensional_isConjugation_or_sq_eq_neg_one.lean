-- Prove2me | solution 1 for BookProof.ChapterSchurFiniteDimensional.isConjugation_or_sq_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:25:43.488995+00:00
-- url     : https://prove2.me/submissions/436f9f37-d9f2-4ad6-85f7-4686a2dcd84d

-- Generated from ChapterSchurFiniteDimensional.lean — solution of BookProof.ChapterSchurFiniteDimensional.isConjugation_or_sq_eq_neg_one
import Mathlib
import Definitions.hex_64.hex_0f.Def_ChapterSchurFiniteDimensional
import Theorems.hex_ee.hex_ba.Thm_BookProof_ChapterSchurFiniteDimensional_antiUnitary_sq_of_irreducible_finiteDimensional
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_3e.hex_64.Def_ChapterA1
open BookProof.ChapterSchurFiniteDimensional



open scoped ComplexConjugate InnerProductSpace


open BookProof.ChapterA BookProof.ChapterA.System
open BookProof.ChapterA
open BookProof.ChapterA BookProof.ChapterA

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 1000000 in
theorem solution [FiniteDimensional ℂ V] [Nontrivial V]
    (M : System ℂ V) (hirr : M.IsIrreducible) {θ : AntiUnitary V}
    (hθ : CommutesAntiUnitary M θ) :
    IsConjugation M θ ∨ ((∀ x, θ (θ x) = -x) ∧ ∀ m ∈ M.ops, ∀ x, θ (m x) = m (θ x)) := by

  rcases antiUnitary_sq_of_irreducible_finiteDimensional M hirr hθ with h | h
  · exact Or.inl ⟨h, fun m hm x => hθ m hm x⟩
  · exact Or.inr ⟨h, fun m hm x => hθ m hm x⟩
