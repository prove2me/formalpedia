-- Prove2me | Theorems.hex_43.hex_d1.Thm_GlobalTheory_T_harrisTaylorOrder_traceForm_nondegenerate
-- name    : GlobalTheory.T.harrisTaylorOrder_traceForm_nondegenerate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:35.181131+00:00
-- url     : https://prove2.me/theorems/43d18fc4-c90a-5a97-96e9-c27c7c9d2fc2
-- title:
--   T: harris Taylor Order trace Form nondegenerate
-- statement:
--   The T construction uses the harris Taylor Order trace Form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerateStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorOrderTraceFormNondegenerateStatement.lean#L8-L9

import Mathlib
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerate
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_2e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerateStatement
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

theorem GlobalTheory.T.harrisTaylorOrder_traceForm_nondegenerate : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (x : D.O), (∀ y : D.O, LinearMap.trace ℤ D.O (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0 := by sorry
