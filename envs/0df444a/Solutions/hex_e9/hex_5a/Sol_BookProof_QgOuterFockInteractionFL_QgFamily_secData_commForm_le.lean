-- Prove2me | solution 1 for BookProof.QgOuterFockInteractionFL.QgFamily.secData_commForm_le
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-22T05:28:36.702819+00:00
-- url     : https://prove2.me/submissions/d29e27e4-395c-4872-887b-d36dc3f20f84

import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Theorems.hex_bd.hex_f9.Thm_BookProof_SqSumFarisLavine_commForm_sqSumOp_le
import Theorems.hex_71.hex_24.Thm_BookProof_SqSumFarisLavine_sum_gradFun_sq_le_of_schur
import Theorems.hex_dc.hex_e8.Thm_BookProof_QgOuterFockCoreFL_commForm_congr
import Theorems.hex_87.hex_98.Thm_BookProof_QgOuterFockCoreFL_quadForm_congr
import Theorems.hex_fd.hex_26.Thm_BookProof_QgOuterFockFL_harmFried_op_core
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
open BookProof.HermiteProductCore
open BookProof.QgHermiteOscillator
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.QgOuterFockInteractionFL
open BookProof.QgOuterFockInteractionFL.QgFamily



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine

noncomputable section

variable (F : QgFamily)

theorem solution (F : QgFamily) (n : ℕ) (p : (F.secData n).C₀) :
    |commForm (F.secData n).H₀ (F.secData n).coreN p|
      ≤ F.flc * quadForm (F.secData n).coreN p := by
  have hN : (F.secData n).coreN p = BookProof.QgHermiteOscillator.harmCore p := by
    change (harmFried (n * 84)).op (Submodule.inclusion _ p) = _
    exact (BookProof.QgOuterFockFL.harmFried_op_core (n * 84) p _).trans rfl
  have hc : commForm (F.secData n).H₀ (F.secData n).coreN p
      = commForm (sqSumOp (F.kap n) (F.vv n)) BookProof.QgHermiteOscillator.harmCore p :=
    BookProof.QgOuterFockCoreFL.commForm_congr _ _ _ _ p p rfl hN
  have hq : quadForm (F.secData n).coreN p = quadForm BookProof.QgHermiteOscillator.harmCore p :=
    BookProof.QgOuterFockCoreFL.quadForm_congr _ _ p p rfl hN
  rw [hc, hq]
  exact BookProof.SqSumFarisLavine.commForm_sqSumOp_le F.km_nonneg (F.kap_le n) F.ab_nonneg
    (BookProof.SqSumFarisLavine.sum_gradFun_sq_le_of_schur F.a_nonneg F.b_nonneg
      (F.row_le n) (F.col_le n)) p
