-- Prove2me | solution 1 for BookProof.SmComparisonFull.smFullChain_length
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-04T23:56:16.904929+00:00
-- url     : https://prove2.me/submissions/b6c5f7b4-7b06-4a3a-8d96-988bb1382b1f

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_24.hex_ea.Def_ChapterTensorSumChain
import Definitions.hex_67.hex_8c.Def_ChapterSmComparison
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_6a.hex_76.Def_ChapterSmComparisonFull
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa

open BookProof.FarisLavine
open BookProof.ScalaronEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open MeasureTheory

noncomputable section

theorem solution : BookProof.SmComparisonFull.smFullFactors.length + 1 = 160 := by
  simp [BookProof.SmComparisonFull.smFullFactors]
