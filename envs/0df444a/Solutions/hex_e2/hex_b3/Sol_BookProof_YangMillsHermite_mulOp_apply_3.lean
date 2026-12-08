-- Prove2me | solution 3 for BookProof.YangMillsHermite.mulOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:21.589479+00:00
-- url     : https://prove2.me/submissions/41545985-9ba6-41ea-9424-29f7814c6577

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
  | (try unfold mulOp; first | rfl | simp_all | ring | omega | grind | aesop)
