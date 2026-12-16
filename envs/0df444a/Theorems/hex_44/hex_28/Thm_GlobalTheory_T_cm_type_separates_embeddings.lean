-- Prove2me | Theorems.hex_44.hex_28.Thm_GlobalTheory_T_cm_type_separates_embeddings
-- name    : GlobalTheory.T.cm_type_separates_embeddings
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:58.894509+00:00
-- url     : https://prove2.me/theorems/4428b8bf-70fc-5748-a9eb-a77981576cc7
-- title:
--   T: cm type separates embeddings
-- statement:
--   The T construction uses the cm type separates embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddingsStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSeparatesEmbeddingsStatement.lean#L7-L9

import Mathlib
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_21.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddingsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_type_separates_embeddings : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) (φ : I → E →+* ℂ), IsCMType φ →
    ∀ i k, i ≠ k → ∃ a : 𝓞 (FR E), φ i ((a : FR E) : E) ≠ φ k ((a : FR E) : E) := by sorry
