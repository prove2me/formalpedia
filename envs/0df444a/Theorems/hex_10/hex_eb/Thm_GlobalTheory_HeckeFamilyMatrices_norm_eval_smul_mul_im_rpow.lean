-- Prove2me | Theorems.hex_10.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_norm_eval_smul_mul_im_rpow
-- name    : GlobalTheory.HeckeFamilyMatrices.norm_eval_smul_mul_im_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:58.726476+00:00
-- url     : https://prove2.me/theorems/10ebb4da-c556-54ff-9dca-af22e13c1dd6
-- title:
--   Hecke Family Matrices: norm eval smul mul im rpow
-- statement:
--   The Hecke Family Matrices construction uses the norm eval smul mul im rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormEvalSmulMulImRpowPolyDegreeSlash.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormEvalSmulMulImRpowPolyDegreeSlash.lean#L10-L34

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
import Definitions.hex_f7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEvalSmulMulImRpowPolyDegreeSlash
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.norm_eval_smul_mul_im_rpow : ∀ (w : ℕ) (σ : SL(2, ℤ)) (P : ℂ[X]) (τ : ℍ), P ∈ degreeLT ℂ (w + 1) → ‖P.eval ((σ • τ : ℍ) : ℂ)‖ * (σ • τ).im ^ (-(w : ℝ) / 2) = ‖(slP w (mat σ) P).eval (τ : ℂ)‖ * τ.im ^ (-(w : ℝ) / 2) := by sorry
