-- Prove2me | solution 2 for BookProof.HermiteProductBasis.annPoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:23.316964+00:00
-- url     : https://prove2.me/submissions/46bb5370-fe4b-4685-a627-a3b3fcb0ce93

-- Generated from ChapterHermiteProductBasis.lean — theorem BookProof.HermiteProductBasis.annPoly_apply
import Mathlib
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis







open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    annPoly i p = pderiv i p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold annPoly; try unfold pderiv; first | rfl | simp_all | ring | omega | grind | aesop)
