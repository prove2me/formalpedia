-- Prove2me | Theorems.hex_19.hex_f0.Thm_GlobalTheory_reduced_quot_tensor_of_reduced_modp
-- name    : GlobalTheory.reduced_quot_tensor_of_reduced_modp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:35.690298+00:00
-- url     : https://prove2.me/theorems/19f0be21-c042-44a4-8788-49fd93843318
-- title:
--   Global Theory: reduced quot tensor of reduced modp
-- statement:
--   The Global Theory construction uses the reduced quot tensor of reduced modp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedQuotTensorOfReducedModP.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedQuotTensorOfReducedModP.lean#L7-L33

import Mathlib
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModP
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
open GlobalTheory

theorem GlobalTheory.reduced_quot_tensor_of_reduced_modp :
    ∀ (O : Type) [CommRing O] (k : Type) [Field k] (p : ℕ) (ϖ : O), (p : k) = 0 →
      IsReduced (k ⊗[ℤ] (O ⧸ Ideal.span {(p : O), ϖ})) →
      IsReduced ((k ⊗[ℤ] O) ⧸ Ideal.span {(1 : k) ⊗ₜ[ℤ] ϖ}) := by sorry
