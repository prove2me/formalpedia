-- Prove2me | Theorems.hex_48.hex_b5.Thm_GlobalTheory_exists_pow_smul_eq_zero_of_localizedModule_map_injective
-- name    : GlobalTheory.exists_pow_smul_eq_zero_of_localizedModule_map_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:03.070073+00:00
-- url     : https://prove2.me/theorems/48b5954c-fd58-45ed-89c0-beb0ed2764ce
-- title:
--   Global Theory: exists pow smul eq zero of localized Module map injective
-- statement:
--   The Global Theory construction uses the exists pow smul eq zero of localized Module map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L75-L98

import Mathlib
import Definitions.hex_6e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.exists_pow_smul_eq_zero_of_localizedModule_map_injective
    {R M Q : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (φ : M →ₗ[R] Q) (f : R)
    (h : ∀ (P : Ideal R) [P.IsPrime], f ∉ P →
      Function.Injective (LocalizedModule.map P.primeCompl φ))
    (k : M) (hk : φ k = 0) : ∃ n : ℕ, f ^ n • k = 0 := by sorry
