-- Prove2me | solution 1 for GlobalTheory.GradedLine.unit_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:54.791949+00:00
-- url     : https://prove2.me/submissions/70e4b793-2243-4fa7-bf5c-059bbccc33e5

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
namespace GlobalTheory.GradedLine
theorem _root_.solution {M : Matrix Unit Unit ℂ} (hu : IsUnit M.det) (X : Matrix Unit Unit ℂ) :
    M⁻¹ * X * M = X := by
  have h : M⁻¹ * X = X * M⁻¹ := by ext ⟨⟩ ⟨⟩; simp [mul_apply, mul_comm]
  rw [h, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.GradedLine
