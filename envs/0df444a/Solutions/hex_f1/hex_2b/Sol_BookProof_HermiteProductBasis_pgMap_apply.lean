-- Prove2me | solution 1 for BookProof.HermiteProductBasis.pgMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:17.741768+00:00
-- url     : https://prove2.me/submissions/0dd8b73b-24f2-4d52-b27b-085d1b63525f

-- Generated from ChapterHermiteProductBasis.lean — theorem BookProof.HermiteProductBasis.pgMap_apply
import Mathlib
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis







open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (p : MvPolynomial (Fin d) ℂ) : pgMap p = pgLp p := by 
  rfl
