-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.zeroSec_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:21.556905+00:00
-- url     : https://prove2.me/submissions/6b1f31c2-f281-4b8a-ab71-caf2035742c4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
import Theorems.hex_d6.hex_fa.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_dflat_zero_apply
import Theorems.hex_17.hex_b6.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_fderiv_zeroSec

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
    (om0 τ (zeroSec g b)).compContinuousLinearMap (fderiv ℝ (zeroSec g) b) = 0 := by
  ext v
  simp only [om0, fderiv_zeroSec, zeroSec, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hc : (⇑(dflat τ (b, 0)) ∘ ⇑(ContinuousLinearMap.inl ℝ E (Fin g → ℂ)) ∘ v) = 0 := by
    funext i; simp [dflat_zero_apply]
  rw [hc, ContinuousAlternatingMap.map_zero]; rfl
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
