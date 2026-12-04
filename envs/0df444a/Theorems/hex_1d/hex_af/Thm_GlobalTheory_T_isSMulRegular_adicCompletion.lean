-- Prove2me | Theorems.hex_1d.hex_af.Thm_GlobalTheory_T_isSMulRegular_adicCompletion
-- name    : GlobalTheory.T.isSMulRegular_adicCompletion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:52.358374+00:00
-- url     : https://prove2.me/theorems/1dafd5e8-ccac-5775-8065-2fc5e1c825a6
-- title:
--   T: is SMul Regular adic Completion
-- statement:
--   The T construction uses the is SMul Regular adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularAdicCompletionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularAdicCompletionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bf.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletion
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSMulRegular_adicCompletion : ∀ (p : ℕ) (A : Type) [CommRing A], IsSMulRegular A (p : A) → IsSMulRegular (AdicCompletion (Ideal.span {(p : A)}) A) (p : AdicCompletion (Ideal.span {(p : A)}) A) := by sorry
