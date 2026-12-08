-- Prove2me | solution 3 for BookProof.ChapterDiffuseUnitaryModel.cdfUnitary_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:39.860594+00:00
-- url     : https://prove2.me/submissions/48e27eb6-a5f6-45d5-81a3-faa473ff46cb

-- Generated from ChapterDiffuseUnitaryModel.lean — theorem BookProof.ChapterDiffuseUnitaryModel.cdfUnitary_apply
import Definitions.hex_72.hex_17.Def_ChapterDiffuseCdfModel
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Mathlib
import Definitions.hex_e2.hex_08.Def_ChapterDiffuseUnitaryModel
open BookProof.ChapterDiffuseUnitaryModel


noncomputable section

open MeasureTheory ProbabilityTheory Filter


open BookProof.ChapterDiffuseCdfModel BookProof.ChapterLinftyMultiplication

variable (mu : Measure ℝ) [IsProbabilityMeasure mu] [NullSingletonClass mu]
theorem solution (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    cdfUnitary mu f = cdfComp mu f := by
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
  | (try unfold cdfUnitary; try unfold cdfComp; first | rfl | simp_all | ring | omega | grind | aesop)
