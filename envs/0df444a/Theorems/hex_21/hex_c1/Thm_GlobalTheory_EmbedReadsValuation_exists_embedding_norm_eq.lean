-- Prove2me | Theorems.hex_21.hex_c1.Thm_GlobalTheory_EmbedReadsValuation_exists_embedding_norm_eq
-- name    : GlobalTheory.EmbedReadsValuation.exists_embedding_norm_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:08.253992+00:00
-- url     : https://prove2.me/theorems/21c16220-636a-5f08-89d9-28974319434a
-- title:
--   Embed Reads Valuation: exists embedding norm eq
-- statement:
--   The Embed Reads Valuation construction uses the exists embedding norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L81-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean#L81-L143

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.EmbedReadsValuation

theorem GlobalTheory.EmbedReadsValuation.exists_embedding_norm_eq :
    ∀ {K : Type} [Field K] [NumberField K] (pl : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime],
      (p : 𝓞 K) ∈ pl.asIdeal → ∀ (T : CDVR) (io : K →+* T.Fr) (e : ℕ), OverLa pl T.V io e → T.FinRes →
      ∃ jm : T.Fr →+* ℂ_[p], ∀ z : T.Fr, z ≠ 0 →
        ‖jm z‖ = (p : ℝ) ^ (-((vV T.V z : ℝ) / (vV T.V (io (p : K)) : ℝ))) := by sorry
