-- Prove2me | solution 3 for BookProof.QgHermiteFriedrichs.coordLine_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:42.066502+00:00
-- url     : https://prove2.me/submissions/78290c9e-a581-47da-a9fb-e074323f5b7d

-- Generated from ChapterQgHermiteFriedrichs.lean — theorem BookProof.QgHermiteFriedrichs.coordLine_apply
import Mathlib
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.QgHermiteFriedrichs







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.Starobinsky
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension

noncomputable section

variable {d : ℕ}































variable (W : Vd d → ℝ)
theorem solution (x : Vd d) (j : Fin d) (s : ℝ) (i : Fin d) :
    (coordLine x j s) i = Function.update x.ofLp j s i := by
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
  | (try unfold coordLine; try unfold Function.update; try unfold x.ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
