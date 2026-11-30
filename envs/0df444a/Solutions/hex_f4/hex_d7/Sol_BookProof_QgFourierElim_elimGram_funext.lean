-- Prove2me | solution 1 for BookProof.QgFourierElim.elimGram_funext
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T21:36:27.189721+00:00
-- url     : https://prove2.me/submissions/ca542684-fd0c-4ed7-aaf5-ed3e09030852

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.elimGram_funext
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Theorems.hex_dc.hex_f3.Thm_BookProof_QgFourierElim_elimGram_eq_contTorsionGram
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution : elimGram = contTorsionGram := by

  funext x y
  exact elimGram_eq_contTorsionGram x y
