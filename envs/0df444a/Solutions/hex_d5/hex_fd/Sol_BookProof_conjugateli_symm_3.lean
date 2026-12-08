-- Prove2me | solution 3 for BookProof.conjugateli_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:01.573195+00:00
-- url     : https://prove2.me/submissions/f58b5f06-6953-4993-9630-90a9869845cb

-- Generated from ChapterA4.lean — theorem BookProof.conjugateₗᵢ_symm
import Mathlib
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof



open MeasureTheory




variable {R E E' : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [Module R E] [Module R E']
theorem solution (Θ : E ≃ₗᵢ[R] E') (A : E ≃ₗᵢ[R] E) :
    (conjugateₗᵢ Θ A).symm = conjugateₗᵢ Θ A.symm := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold symm; try unfold A.symm; first | rfl | ring | abel | norm_num | simp_all | grind)
