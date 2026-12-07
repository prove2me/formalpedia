-- Prove2me | Theorems.hex_07.hex_50.Thm_GlobalTheory_PrimeEmbedding_exists_embedding_norm_eq
-- name    : GlobalTheory.PrimeEmbedding.exists_embedding_norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:38:40.705604+00:00
-- url     : https://prove2.me/theorems/075022c7-60b0-508e-8a5e-8cd2891232a5
-- title:
--   Prime Embedding: exists embedding norm eq
-- statement:
--   The Prime Embedding construction uses the exists embedding norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicEmbeddingValuationNorm.lean#L14-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicEmbeddingValuationNorm.lean#L14-L60

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.PrimeEmbedding

theorem GlobalTheory.PrimeEmbedding.exists_embedding_norm_eq (L : Type) [Field L] [NumberField L] (𝔓 : HeightOneSpectrum (𝓞 L))
    (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : 𝓞 L) ∈ 𝔓.asIdeal) :
    ∃ i : L →+* ℂ_[ℓ], 0 < vAdd 𝔓 (ℓ : L) ∧ ∀ z : L, z ≠ 0 →
      ‖i z‖ = (ℓ : ℝ) ^ (-((vAdd 𝔓 z : ℝ) / (vAdd 𝔓 (ℓ : L) : ℝ))) := by sorry
