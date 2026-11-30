-- Prove2me | Theorems.hex_0c.hex_60.Thm_GlobalTheory_T_unramified_embeddings_separating_combination
-- name    : GlobalTheory.T.unramified_embeddings_separating_combination
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:55.926298+00:00
-- url     : https://prove2.me/theorems/0c605e20-9af8-43f0-b9ec-93fd41f27cf9
-- title:
--   T: unramified embeddings separating combination
-- statement:
--   The T construction uses the unramified embeddings separating combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombinationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombinationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
import Mathlib
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombinationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramified_embeddings_separating_combination : ∀ (E : Type) [Field E] [NumberField E] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (p : ℕ), p.Prime → ‖(p : C)‖ < 1 → ¬ p ∣ (NumberField.discr E).natAbs → ∀ σ : E →+* C, ∃ (n : ℕ) (a : Fin n → 𝓞 E) (c : Fin n → C), (∀ j, ‖c j‖ ≤ 1) ∧ ∑ j, c j * σ (a j : E) = 1 ∧ ∀ φ : E →+* C, φ ≠ σ → ∑ j, c j * φ (a j : E) = 0 := by sorry
