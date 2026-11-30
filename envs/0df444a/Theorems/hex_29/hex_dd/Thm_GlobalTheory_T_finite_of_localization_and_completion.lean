-- Prove2me | Theorems.hex_29.hex_dd.Thm_GlobalTheory_T_finite_of_localization_and_completion
-- name    : GlobalTheory.T.finite_of_localization_and_completion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:30.683966+00:00
-- url     : https://prove2.me/theorems/29ddbf6b-72e9-5031-a684-a04ffa7015bd
-- title:
--   T: finite of localization and completion
-- statement:
--   The T construction uses the finite of localization and completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletionStatement.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletionStatement.lean#L6-L13

import Mathlib
import Definitions.hex_ca.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletion
import Mathlib
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_of_localization_and_completion : ∀ (A : Type) [CommRing A] (f : A),
  (∀ (Q : Type) [AddCommGroup Q] [Module A Q], (∀ q : Q, ∃ k : ℕ, f ^ k • q = 0) →
    Subsingleton (TensorProduct A (AdicCompletion (Ideal.span {f}) A) Q) → Subsingleton Q) →
  ∀ (N : Type) [AddCommGroup N] [Module A N],
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) N) →
  Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) N) →
  Module.Finite A N := by sorry
