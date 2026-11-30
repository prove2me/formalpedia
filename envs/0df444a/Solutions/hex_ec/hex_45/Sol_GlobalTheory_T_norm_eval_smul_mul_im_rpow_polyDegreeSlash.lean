-- Prove2me | solution 1 for GlobalTheory.T.norm_eval_smul_mul_im_rpow_polyDegreeSlash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:52.488127+00:00
-- url     : https://prove2.me/submissions/e883d231-0d76-4ff5-99ed-53ec95f15a61

import Mathlib
import Definitions.hex_f7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEvalSmulMulImRpowPolyDegreeSlash
import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEvalSmulMulImRpowPolyDegreeSlashStatement
import Theorems.hex_10.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_norm_eval_smul_mul_im_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (w : ℕ) (σ : SL(2, ℤ)) (P : ℂ[X]) (τ : ℍ), P ∈ degreeLT ℂ (w + 1) → ‖P.eval ((σ • τ : ℍ) : ℂ)‖ * (σ • τ).im ^ (-(w : ℝ) / 2) = ‖(slP w (mat σ) P).eval (τ : ℂ)‖ * τ.im ^ (-(w : ℝ) / 2) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.norm_eval_smul_mul_im_rpow | exact GlobalTheory.HeckeFamilyMatrices.norm_eval_smul_mul_im_rpow | (intros; apply GlobalTheory.HeckeFamilyMatrices.norm_eval_smul_mul_im_rpow <;> assumption)
end _root_.GlobalTheory.T
