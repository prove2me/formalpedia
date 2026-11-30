-- Prove2me | Theorems.hex_46.hex_b8.Thm_GlobalTheory_exists_smul_mem_range_of_surjective_localizedModule_map
-- name    : GlobalTheory.exists_smul_mem_range_of_surjective_localizedModule_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:42.065055+00:00
-- url     : https://prove2.me/theorems/46b85b5d-cb68-48e9-a97a-7e182edaac27
-- title:
--   Global Theory: exists smul mem range of surjective localized Module map
-- statement:
--   The Global Theory construction uses the exists smul mem range of surjective localized Module map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L28-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L28-L57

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

theorem GlobalTheory.exists_smul_mem_range_of_surjective_localizedModule_map
    {R M Q : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] (P : Ideal R) [P.IsPrime] (φ : M →ₗ[R] Q)
    (hs : Function.Surjective (LocalizedModule.map P.primeCompl φ)) :
    ∃ f ∉ P, ∀ q : Q, f • q ∈ LinearMap.range φ := by sorry
