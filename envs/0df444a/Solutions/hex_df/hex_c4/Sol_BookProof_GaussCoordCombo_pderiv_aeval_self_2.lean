-- Prove2me | solution 2 for BookProof.GaussCoordCombo.pderiv_aeval_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:08.220812+00:00
-- url     : https://prove2.me/submissions/dd28fe3a-9f98-4eef-8dc1-039689e94910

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
