-- Prove2me | solution 1 for GlobalTheory.GradedLine.adaptedGram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:02.226485+00:00
-- url     : https://prove2.me/submissions/86769a2b-d963-4028-beb3-22a098ea4718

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
    adaptedGram H π A x = ((e x)⁻¹ * A x)ᵀ * ((e x)⁻¹ * A x)ᴴᵀ := by
  have hu := isUnit_det_frame he hx
  have hg := gram_frame he hx
  have hA : A x = e x * ((e x)⁻¹ * A x) := (mul_nonsing_inv_cancel_left _ _ hu).symm
  generalize (e x)⁻¹ * A x = S at hA ⊢
  generalize e x = f at hA hg ⊢
  rw [adaptedGram, hA, transpose_mul, conjTranspose_mul, transpose_mul]
  calc Sᵀ * fᵀ * H (π x) * (fᴴᵀ * Sᴴᵀ) = Sᵀ * (fᵀ * H (π x) * fᴴᵀ) * Sᴴᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg, Matrix.mul_one]
end GlobalTheory.GradedLine
