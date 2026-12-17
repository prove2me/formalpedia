-- Prove2me | Theorems.hex_01.hex_72.Thm_GlobalTheory_VandermondeEmbeddingVanishing_eq_zero_of_embeddings
-- name    : GlobalTheory.VandermondeEmbeddingVanishing.eq_zero_of_embeddings
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:34:51.360477+00:00
-- url     : https://prove2.me/theorems/0172e52a-be7d-521f-af5b-3a53c1aa1e07
-- title:
--   Vandermonde Embedding Vanishing: eq zero of embeddings
-- statement:
--   The Vandermonde Embedding Vanishing construction uses the eq zero of embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfEmbeddings.lean#L8-L23

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.VandermondeEmbeddingVanishing

theorem GlobalTheory.VandermondeEmbeddingVanishing.eq_zero_of_embeddings {K L Ω : Type} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra K Ω]
    [Module.Finite K L] [Algebra.IsSeparable K L] {ι : Type} [Fintype ι] (b : Module.Basis ι K L) (c : ι → Ω)
    (h : ∀ s : L →ₐ[K] Ω, ∑ t, s (b t) * c t = 0) : c = 0 := by sorry
