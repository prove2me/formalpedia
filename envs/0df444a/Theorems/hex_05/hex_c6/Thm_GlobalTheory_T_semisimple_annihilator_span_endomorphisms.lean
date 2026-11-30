-- Prove2me | Theorems.hex_05.hex_c6.Thm_GlobalTheory_T_semisimple_annihilator_span_endomorphisms
-- name    : GlobalTheory.T.semisimple_annihilator_span_endomorphisms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:01.865869+00:00
-- url     : https://prove2.me/theorems/05c63155-9a0c-44dc-ba98-9199d1aa31f2
-- title:
--   T: semisimple annihilator span endomorphisms
-- statement:
--   The T construction uses the semisimple annihilator span endomorphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleAnnihilatorSpanEndomorphismsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleAnnihilatorSpanEndomorphismsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphisms
import Mathlib
import Definitions.hex_02.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphismsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semisimple_annihilator_span_endomorphisms : ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M], IsSemisimpleModule R M → ∀ (n : ℕ) (w : Fin n → M) (v : M), (∀ a : R, (∀ j, a • w j = 0) → a • v = 0) → ∃ f : Fin n → (M →ₗ[R] M), v = ∑ j, f j (w j) := by sorry
