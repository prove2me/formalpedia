-- Prove2me | Theorems.hex_26.hex_ff.Thm_BookProof_QgOuterFockFlow_secN_dom_dense
-- name    : BookProof.QgOuterFockFlow.secN_dom_dense
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T10:18:15.026227+00:00
-- url     : https://prove2.me/theorems/26ffffab-de49-4d1f-9a3a-e33fa549c2d4
-- title:
--   The Lean 4 theorem `secN_dom_dense` in the `ChapterQgOuterFockFlow` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `secN_dom_dense` in the `ChapterQgOuterFockFlow` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQgOuterFockFlow.lean

-- Generated from ChapterQgOuterFockFlow.lean — theorem BookProof.QgOuterFockFlow.secN_dom_dense
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
open Filter Topology
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open BookProof.ChapterSirkTrotterKato

noncomputable section

variable {ι : Type*} (W : WallPot) (Q : QgModeData ι)

theorem BookProof.QgOuterFockFlow.secN_dom_dense : Dense (((secN W Q).dom : Submodule ℂ (Sec ι)) : Set (Sec ι)) := by sorry
