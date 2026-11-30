-- Prove2me | Theorems.hex_44.hex_0b.Thm_BookProof_QgOuterFockFL_qgOuterCore_le_friedDom
-- name    : BookProof.QgOuterFockFL.qgOuterCore_le_friedDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:46:30.510972+00:00
-- url     : https://prove2.me/theorems/440bc2b2-b366-4cc7-bb0a-2fa04b59ea21
-- title:
--   `BookProof.QgOuterFockFL.qgOuterCore_le_friedDom` : qgOuterCore ≤ qgOuterFriedDom
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFarisLavine`.
--
--   `BookProof.QgOuterFockFL.qgOuterCore_le_friedDom` : qgOuterCore ≤ qgOuterFriedDom
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFL.qgOuterCore_le_friedDom`.

-- Generated from ChapterQgOuterFockFarisLavine.lean — theorem BookProof.QgOuterFockFL.qgOuterCore_le_friedDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.DirectSumEsa
open BookProof.HermiteProductCore
open BookProof.QgHermiteOscillator
open BookProof.QgOuterFock
open BookProof.QgOuterFockFL


open scoped ENNReal


open BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.HashimotoShiftInvert
open BookProof.QgHermiteOscillator
open BookProof.HermiteProductCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]
variable (C : ∀ i, Comparison (G i))
variable (H : ∀ i, (C i).dom →ₗ[ℂ] G i)
variable {C H}

theorem BookProof.QgOuterFockFL.qgOuterCore_le_friedDom : qgOuterCore ≤ qgOuterFriedDom := by sorry
