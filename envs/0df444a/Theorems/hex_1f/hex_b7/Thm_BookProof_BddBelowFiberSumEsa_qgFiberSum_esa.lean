-- Prove2me | Theorems.hex_1f.hex_b7.Thm_BookProof_BddBelowFiberSumEsa_qgFiberSum_esa
-- name    : BookProof.BddBelowFiberSumEsa.qgFiberSum_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-03T13:16:06.31663+00:00
-- url     : https://prove2.me/theorems/1fb7c5da-6dde-4b25-9819-5dd2c7e34853
-- title:
--   The Lean 4 theorem `qgFiberSum_esa` in the `ChapterBddBelowFiberSumEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `qgFiberSum_esa` in the `ChapterBddBelowFiberSumEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterBddBelowFiberSumEsa.lean

-- Generated from ChapterBddBelowFiberSumEsa.lean — theorem BookProof.BddBelowFiberSumEsa.qgFiberSum_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Theorems.hex_2f.hex_e7.Thm_BookProof_BddBelowFiberSumEsa_contDiff_qgFiberV
open BookProof.BddBelowFiberSumEsa

variable {ι : Type*}



open MeasureTheory
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa

noncomputable section

theorem BookProof.BddBelowFiberSumEsa.qgFiberSum_esa {M alpha : ℝ} (halpha : 0 < alpha) {d : ℕ} (omega : Fin d → ℝ) :
    EssentiallySelfAdjointOn (fiberCore (Option (Fin d)))
      (fiberSumHam (qgFiberV M alpha omega) (contDiff_qgFiberV M alpha omega)) := by sorry
