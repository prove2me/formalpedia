-- Prove2me | solution 1 for BookProof.SqSumFarisLavine.harmCore_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-02T17:42:26.629985+00:00
-- url     : https://prove2.me/submissions/f6fe0be0-e536-4396-99c7-ed13a7822091

-- Generated from ChapterSqSumFarisLavine.lean — solution of BookProof.SqSumFarisLavine.harmCore_symmetricOn
import Mathlib
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Theorems.hex_bc.hex_06.Thm_BookProof_QgHermiteFriedrichs_hamCore_symmetricOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_b6.hex_5e.Def_ChapterHermiteQuadraticEsa
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.SqSumFarisLavine




open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.HermiteQuadraticEsa
open BookProof.QgOuterFock
open BookProof.GaussCoreQuadBounds

noncomputable section

variable {D : ℕ} {R : Type*} [Fintype R]

variable {D : ℕ} {R : Type*} [Fintype R]

set_option maxHeartbeats 1000000 in
theorem solution : SymmetricOn (polyGaussCore (d := D)) (harmCore (d := D)) := hamCore_symmetricOn _ _ _
