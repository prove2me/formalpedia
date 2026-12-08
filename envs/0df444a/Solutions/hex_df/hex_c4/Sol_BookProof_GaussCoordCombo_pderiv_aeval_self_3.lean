-- Prove2me | solution 3 for BookProof.GaussCoordCombo.pderiv_aeval_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:32.894095+00:00
-- url     : https://prove2.me/submissions/1d126e4e-a845-4a63-8d73-965d2678fee9

-- Generated from ChapterGaussCoordCombo.lean — theorem BookProof.GaussCoordCombo.pderiv_aeval_self
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
open BookProof.GaussCoordCombo



open MvPolynomial BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}
theorem solution (i : Fin d) (f : Polynomial ℂ) :
    pderiv i (Polynomial.aeval (X i : MvPolynomial (Fin d) ℂ) f)
      = Polynomial.aeval (X i : MvPolynomial (Fin d) ℂ) (Polynomial.derivative f) := by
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
  | (try unfold MvPolynomial; try unfold Polynomial.derivative; first | rfl | simp_all | ring | omega | grind | aesop)
