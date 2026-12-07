-- Prove2me | solution 2 for BookProof.YangMillsHermite.mulOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:22.06628+00:00
-- url     : https://prove2.me/submissions/7f1fae66-8f39-4f33-a7e5-877efb4dbfdd

-- Generated from ChapterYangMillsHermite.lean — theorem BookProof.YangMillsHermite.mulOp_apply
import Mathlib
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.FriedrichsExtension BookProof.HashimotoShiftInvert

noncomputable section

variable {d : ℕ}
theorem solution (f p : MvPolynomial (Fin d) ℂ) : mulOp f p = f * p := by 
  rfl
