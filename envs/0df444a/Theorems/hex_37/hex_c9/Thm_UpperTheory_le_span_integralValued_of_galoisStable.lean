-- Prove2me | Theorems.hex_37.hex_c9.Thm_UpperTheory_le_span_integralValued_of_galoisStable
-- name    : UpperTheory.le_span_integralValued_of_galoisStable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:32:51.050458+00:00
-- url     : https://prove2.me/theorems/37c90c9b-e825-4c63-9b93-9f5a0463dbce
-- title:
--   Upper Theory: le span integral Valued of galois Stable
-- statement:
--   The Upper Theory construction uses the le span integral Valued of galois Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LeSpanIntegralValuedOfGaloisStable.lean#L26-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LeSpanIntegralValuedOfGaloisStable.lean#L26-L150

import Mathlib
import Definitions.hex_8f.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LeSpanIntegralValuedOfGaloisStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.le_span_integralValued_of_galoisStable :
    ∀ (O : Type) [CommRing O] [IsDomain O] [Algebra O ℂ] [FaithfulSMul O ℂ] [Algebra.IsAlgebraic O ℂ] (X : Type) [Finite X] (I : Submodule ℂ (X → ℂ)), (∀ γ : ℂ ≃ₐ[O] ℂ, ∀ x ∈ I, (fun g => γ (x g)) ∈ I) → I ≤ Submodule.span ℂ {x | x ∈ I ∧ ∀ g, x g ∈ (algebraMap O ℂ).range} := by sorry
