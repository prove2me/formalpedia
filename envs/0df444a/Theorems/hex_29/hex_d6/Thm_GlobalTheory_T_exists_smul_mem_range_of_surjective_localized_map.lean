-- Prove2me | Theorems.hex_29.hex_d6.Thm_GlobalTheory_T_exists_smul_mem_range_of_surjective_localized_map
-- name    : GlobalTheory.T.exists_smul_mem_range_of_surjective_localized_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:22:11.191925+00:00
-- url     : https://prove2.me/theorems/29d66e41-33ae-4a9b-9896-bcdf787991d1
-- title:
--   T: exists smul mem range of surjective localized map
-- statement:
--   The T construction uses the exists smul mem range of surjective localized map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemRangeOfSurjectiveLocalizedMapStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulMemRangeOfSurjectiveLocalizedMapStatement.lean#L6-L7

import Mathlib
import Definitions.hex_eb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemRangeOfSurjectiveLocalizedMap
import Mathlib
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemRangeOfSurjectiveLocalizedMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_smul_mem_range_of_surjective_localized_map : ∀ (R A B : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (p : Ideal R) [p.IsPrime] (ψ : A →ₐ[R] B), Function.Surjective (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ) → ∀ b : B, ∃ t ∉ p, t • b ∈ ψ.range := by sorry
