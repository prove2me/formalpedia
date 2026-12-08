-- Prove2me | solution 2 for BookProof.HermiteProductBasis.pgMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:18.955778+00:00
-- url     : https://prove2.me/submissions/e262ba74-d564-498e-8022-d95f7a8f32eb

-- Generated from ChapterHermiteProductBasis.lean — theorem BookProof.HermiteProductBasis.pgMap_apply
import Mathlib
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
open BookProof.HermiteProductBasis







open MeasureTheory MvPolynomial BookProof.HermiteCore BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (p : MvPolynomial (Fin d) ℂ) : pgMap p = pgLp p := by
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
  | (try unfold pgMap; try unfold pgLp; first | rfl | simp_all | ring | omega | grind | aesop)
