-- Prove2me | Theorems.hex_20.hex_a6.Thm_GlobalTheory_T_subsingleton_of_adic_completion_tensor
-- name    : GlobalTheory.T.subsingleton_of_adic_completion_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:19.218384+00:00
-- url     : https://prove2.me/theorems/20a6773c-b611-5739-a5ea-3f710f081819
-- title:
--   T: subsingleton of adic completion tensor
-- statement:
--   The T construction uses the subsingleton of adic completion tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfAdicCompletionTensorStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfAdicCompletionTensorStatement.lean#L6-L9

import Mathlib
import Definitions.hex_4a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfAdicCompletionTensor
import Mathlib
import Definitions.hex_64.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfAdicCompletionTensorStatement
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

theorem GlobalTheory.T.subsingleton_of_adic_completion_tensor : ∀ (A : Type) [CommRing A] (f : A) (N : Type) [AddCommGroup N] [Module A N],
  (∀ n : N, ∃ k : ℕ, f ^ k • n = 0) →
  Subsingleton (TensorProduct A (AdicCompletion (Ideal.span {f}) A) N) → Subsingleton N := by sorry
