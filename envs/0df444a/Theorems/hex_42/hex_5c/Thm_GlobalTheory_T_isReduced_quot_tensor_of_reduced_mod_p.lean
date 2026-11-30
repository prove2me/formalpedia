-- Prove2me | Theorems.hex_42.hex_5c.Thm_GlobalTheory_T_isReduced_quot_tensor_of_reduced_mod_p
-- name    : GlobalTheory.T.isReduced_quot_tensor_of_reduced_mod_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:40:28.651515+00:00
-- url     : https://prove2.me/theorems/425c289b-1c8b-4ec0-9cc3-0a364f02ef9b
-- title:
--   T: is Reduced quot tensor of reduced mod p
-- statement:
--   The T construction uses the is Reduced quot tensor of reduced mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedQuotTensorOfReducedModPStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedQuotTensorOfReducedModPStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModP
import Mathlib
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isReduced_quot_tensor_of_reduced_mod_p : ∀ (O : Type) [CommRing O] (k : Type) [Field k] (p : ℕ) (ϖ : O), (p : k) = 0 → IsReduced (k ⊗[ℤ] (O ⧸ Ideal.span {(p : O), ϖ})) → IsReduced ((k ⊗[ℤ] O) ⧸ Ideal.span {(1 : k) ⊗ₜ[ℤ] ϖ}) := by sorry
