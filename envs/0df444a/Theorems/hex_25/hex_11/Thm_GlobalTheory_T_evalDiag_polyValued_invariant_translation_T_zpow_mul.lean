-- Prove2me | Theorems.hex_25.hex_11.Thm_GlobalTheory_T_evalDiag_polyValued_invariant_translation_T_zpow_mul
-- name    : GlobalTheory.T.evalDiag_polyValued_invariant_translation_T_zpow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:26:28.163465+00:00
-- url     : https://prove2.me/theorems/2511befc-e9ef-5739-b23b-baa52a17bbe9
-- title:
--   T: eval Diag poly Valued invariant translation T zpow mul
-- statement:
--   The T construction uses the eval Diag poly Valued invariant translation T zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalDiagPolyValuedInvariantTranslationTZpowMulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalDiagPolyValuedInvariantTranslationTZpowMulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_26.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMul
import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMulStatement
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

theorem GlobalTheory.T.evalDiag_polyValued_invariant_translation_T_zpow_mul : ∀ (w n : ℕ) (V : ℍ → ℂ[X]), (∀ τ, V τ ∈ degreeLT ℂ (w + 1)) → (∀ τ : ℍ, slP w (mat (ModularGroup.T ^ (n : ℤ))) (V (ModularGroup.T ^ (n : ℤ) • τ)) = V τ) → ∀ (m : ℤ) (τ : ℍ), (V (ModularGroup.T ^ ((n : ℤ) * m) • τ)).eval ((ModularGroup.T ^ ((n : ℤ) * m) • τ : ℍ) : ℂ) = (V τ).eval (τ : ℂ) := by sorry
