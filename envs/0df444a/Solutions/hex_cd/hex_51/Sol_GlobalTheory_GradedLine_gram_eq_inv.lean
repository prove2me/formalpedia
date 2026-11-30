-- Prove2me | solution 1 for GlobalTheory.GradedLine.gram_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:14.286145+00:00
-- url     : https://prove2.me/submissions/89575f23-bf84-4f6f-a2d9-8db0204866a3

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_73.hex_97.Thm_GlobalTheory_GradedLine_gram_frame
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.GradedLine
theorem _root_.solution (he : IsUnitaryFlagFrame Y H π A e) {x : E} (hx : x ∈ Y) :
    H (π x) = ((e x)⁻¹)ᵀ * ((e x)⁻¹)ᴴᵀ := by
  have hu := isUnit_det_frame he hx
  have h1 : IsUnit (e x)ᵀ.det := by rwa [det_transpose]
  have h2 : IsUnit (e x)ᴴᵀ.det := by rw [det_transpose, det_conjTranspose]; exact hu.star
  calc H (π x) = ((e x)ᵀ)⁻¹ * ((e x)ᵀ * H (π x) * (e x)ᴴᵀ) * ((e x)ᴴᵀ)⁻¹ := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h1, mul_nonsing_inv _ h2,
          Matrix.mul_one]
    _ = _ := by
        rw [gram_frame he hx, Matrix.mul_one, transpose_nonsing_inv, conjTranspose_nonsing_inv,
          transpose_nonsing_inv]
end GlobalTheory.GradedLine
