-- Prove2me | solution 2 for BookProof.conjugateli_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:28:35.336653+00:00
-- url     : https://prove2.me/submissions/4eeae146-8350-490a-8951-d2a11cb8bfcd

-- Generated from ChapterA4.lean — theorem BookProof.conjugateₗᵢ_symm
import Mathlib
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof



open MeasureTheory




variable {R E E' : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [Module R E] [Module R E']
theorem solution (Θ : E ≃ₗᵢ[R] E') (A : E ≃ₗᵢ[R] E) :
    (conjugateₗᵢ Θ A).symm = conjugateₗᵢ Θ A.symm := by 
  first | rfl | exact Eq.symm (by rfl) | (ext; simp) | simp | simp_all | ring | tauto
