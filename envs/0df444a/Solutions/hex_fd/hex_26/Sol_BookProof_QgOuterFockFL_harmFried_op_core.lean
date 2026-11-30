-- Prove2me | solution 1 for BookProof.QgOuterFockFL.harmFried_op_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-18T08:14:31.528982+00:00
-- url     : https://prove2.me/submissions/efd8b3c8-298b-46ea-96fa-d07747456d41

-- Generated from ChapterQgOuterFockFarisLavine.lean — solution of BookProof.QgOuterFockFL.harmFried_op_core
import Mathlib
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Theorems.hex_f7.hex_76.Thm_BookProof_QgOuterFockFL_friedrichsComparison_extends
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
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
set_option maxHeartbeats 1000000 in
theorem solution (d : ℕ) (p : polyGaussCore (d := d))
    (h : (p : L2d d) ∈ (harmFried d).dom) :
    (harmFried d).op ⟨(p : L2d d), h⟩ = BookProof.QgOuterFockFL.harmCore p := (friedrichsComparison_extends (harmPosSym d) polyGaussCore_dense p).choose_spec
