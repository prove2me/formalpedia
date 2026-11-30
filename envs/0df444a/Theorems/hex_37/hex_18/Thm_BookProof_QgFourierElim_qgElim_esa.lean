-- Prove2me | Theorems.hex_37.hex_18.Thm_BookProof_QgFourierElim_qgElim_esa
-- name    : BookProof.QgFourierElim.qgElim_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-01T21:28:03.978023+00:00
-- url     : https://prove2.me/theorems/3718003d-b525-4f39-b544-07cc08e40d87
-- title:
--   `BookProof.QgFourierElim.qgElim_esa` (W : WallPot) (g : ℝ) : EssentiallySelfAdjointOn (secN W (qgElimModes g)).dom (secData W (qgElimModes g)).ext
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgFourierElimination`.
--
--   `BookProof.QgFourierElim.qgElim_esa` (W : WallPot) (g : ℝ) : EssentiallySelfAdjointOn (secN W (qgElimModes g)).dom (secData W (qgElimModes g)).ext
--
--   Formalization note: Lean 4 identifier `BookProof.QgFourierElim.qgElim_esa`.

-- Generated from ChapterQgFourierElimination.lean — theorem BookProof.QgFourierElim.qgElim_esa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

theorem BookProof.QgFourierElim.qgElim_esa (W : WallPot) (g : ℝ) :
    EssentiallySelfAdjointOn (secN W (qgElimModes g)).dom (secData W (qgElimModes g)).ext := by sorry
