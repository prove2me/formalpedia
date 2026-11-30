-- Prove2me | solution 1 for BookProof.QgOuterFockFL.polyGaussCore_le_harmFriedDom
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:38:13.888438+00:00
-- url     : https://prove2.me/submissions/25fa9a22-0c76-4ae1-b576-d2d95dd40074

-- Generated from ChapterQgOuterFockFarisLavine.lean — solution of BookProof.QgOuterFockFL.polyGaussCore_le_harmFriedDom
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Theorems.hex_f7.hex_76.Thm_BookProof_QgOuterFockFL_friedrichsComparison_extends
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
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

set_option maxHeartbeats 1000000 in
theorem solution (d : ℕ) :
    (polyGaussCore (d := d)) ≤ (harmFried d).dom :=
  fun v hv =>
    (friedrichsComparison_extends (harmPosSym d) polyGaussCore_dense ⟨v, hv⟩).choose
