-- Prove2me | Theorems.hex_34.hex_58.Thm_GlobalTheory_T_one_mem_of_mul_mem_of_det_ne_zero
-- name    : GlobalTheory.T.one_mem_of_mul_mem_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:16.697357+00:00
-- url     : https://prove2.me/theorems/3458e5f7-d748-50df-9fd4-e935e06e0b7f
-- title:
--   T: one mem of mul mem of det ne zero
-- statement:
--   The T construction uses the one mem of mul mem of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemOfMulClosedOfDetNeZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemOfMulClosedOfDetNeZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZero
import Mathlib
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.one_mem_of_mul_mem_of_det_ne_zero : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsIntegral F K] {m : ℕ} (S : Submodule F (Matrix (Fin m) (Fin m) K)), (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → ∀ T ∈ S, T.det ≠ 0 → (1 : Matrix (Fin m) (Fin m) K) ∈ S := by sorry
