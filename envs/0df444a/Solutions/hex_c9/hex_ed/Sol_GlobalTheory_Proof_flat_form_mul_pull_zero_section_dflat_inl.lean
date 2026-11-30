-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.dflat_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:20.399555+00:00
-- url     : https://prove2.me/submissions/8f868770-d3c9-4c69-b510-0073ae16d0aa

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
import Theorems.hex_51.hex_98.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_flatOf_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (b : E) :
    (dflat τ (b, 0)).comp (ContinuousLinearMap.inl ℝ E (Fin g → ℂ)) = 0 := by
  by_cases h : DifferentiableAt ℝ (flat τ) (b, 0)
  · have h1 := h.hasFDerivAt.comp b (hasFDerivAt_prodMk_left (𝕜 := ℝ) b (0 : Fin g → ℂ))
    have h2 : (flat τ ∘ fun e : E => (e, (0 : Fin g → ℂ))) = fun _ => 0 := by
      funext e; simp [flat, flatOf_zero]
    rw [h2] at h1
    exact (h1.unique (hasFDerivAt_const 0 b)).symm ▸ rfl
  · simp [dflat, fderiv_zero_of_not_differentiableAt h]
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
