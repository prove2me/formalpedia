-- Prove2me | Theorems.hex_18.hex_2c.Thm_GlobalTheory_embeddings_eval_onto
-- name    : GlobalTheory.embeddings_eval_onto
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:22.988187+00:00
-- url     : https://prove2.me/theorems/182c6269-dd78-42c2-83b0-f7ed1069fd22
-- title:
--   Global Theory: embeddings eval onto
-- statement:
--   The Global Theory construction uses the embeddings eval onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinBasisCoeffsEmbeddingsEval.lean#L7-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinBasisCoeffsEmbeddingsEval.lean#L7-L53

import Mathlib
import Definitions.hex_f1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.embeddings_eval_onto (L : Type) [Field L] [NumberField L] (K : Type) [Field K] [CharZero K]
    (z : (L →+* K) → K) :
    ∃ y : Fin (Module.finrank ℚ L) → K, ∀ σ : L →+* K,
      ∑ i, σ (Module.finBasis ℚ L i) * y i = z σ := by sorry
