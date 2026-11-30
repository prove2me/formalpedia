-- Prove2me | Theorems.hex_1b.hex_8f.Thm_GlobalTheory_exists_smul_mem_range_of_surjective_localization_map
-- name    : GlobalTheory.exists_smul_mem_range_of_surjective_localization_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:33.908288+00:00
-- url     : https://prove2.me/theorems/1b8f23ce-0c67-4a3b-9955-89ee5a753da7
-- title:
--   Global Theory: exists smul mem range of surjective localization map
-- statement:
--   The Global Theory construction uses the exists smul mem range of surjective localization map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemRangeOfSurjectiveLocalizedMap.lean#L6-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemRangeOfSurjectiveLocalizedMap.lean#L6-L44

import Mathlib
import Definitions.hex_eb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemRangeOfSurjectiveLocalizedMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_smul_mem_range_of_surjective_localization_map
    (R A B : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (p : Ideal R) [p.IsPrime] (ψ : A →ₐ[R] B)
    (hs : Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ)) :
    ∀ b : B, ∃ t ∉ p, t • b ∈ ψ.range := by sorry
