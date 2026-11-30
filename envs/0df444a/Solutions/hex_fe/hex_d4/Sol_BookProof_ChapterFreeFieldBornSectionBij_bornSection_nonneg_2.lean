-- Prove2me | solution 2 for BookProof.ChapterFreeFieldBornSectionBij.bornSection_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-05T21:51:10.708305+00:00
-- url     : https://prove2.me/submissions/0096e2d2-909e-4fff-a346-a657928368c7

import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Mathlib
import Definitions.hex_58.hex_e2.Def_ChapterFreeFieldBornSectionBij

open BookProof.ChapterFreeFieldBornSectionBij MeasureTheory BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj in
theorem solution {n : ℕ} (p : Fin n → ℝ) : bornSection p ∈ nonnegOrthant n := by
  intro k
  exact Real.sqrt_nonneg _
