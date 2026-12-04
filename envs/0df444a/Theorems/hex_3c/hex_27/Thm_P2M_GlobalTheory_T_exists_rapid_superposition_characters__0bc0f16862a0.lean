-- Prove2me | Theorems.hex_3c.hex_27.Thm_P2M_GlobalTheory_T_exists_rapid_superposition_characters__0bc0f16862a0
-- name    : P2M_GlobalTheory_T_exists_rapid_superposition_characters__0bc0f16862a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:33.660453+00:00
-- url     : https://prove2.me/theorems/3c270905-7bd3-529d-965b-e68a9f0e566e
-- title:
--   P2 M Global Theory T exists rapid superposition characters  0bc0f16862a0: P2 M Global Theory T exists rapid superposition characters  0bc0f16862a0
-- statement:
--   The P2 M Global Theory T exists rapid superposition characters  0bc0f16862a0 construction uses the P2 M Global Theory T exists rapid superposition characters  0bc0f16862a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRapidSuperpositionCharactersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRapidSuperpositionCharactersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_15.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharacters
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_rapid_superposition_characters__0bc0f16862a0 : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (Φ : Z → ℂ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : SFinite ν) (κ : X → ℂ) (τ : X → Z →L[ℝ] ℝ), Measurable κ ∧ (∀ z, Measurable fun x => τ x z) ∧ (∀ N : ℕ, Integrable (fun x => ‖κ x‖ * (1 + ‖τ x‖) ^ N) ν) ∧ ∀ z, Φ z = ∫ x, κ x * (𝐞 (τ x z) : ℂ) ∂ν := by sorry

alias «GlobalTheory».«T».«exists_rapid_superposition_characters'» := P2M_GlobalTheory_T_exists_rapid_superposition_characters__0bc0f16862a0
