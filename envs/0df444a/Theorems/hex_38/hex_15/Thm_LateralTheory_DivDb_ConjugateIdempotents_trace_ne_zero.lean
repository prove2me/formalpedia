-- Prove2me | Theorems.hex_38.hex_15.Thm_LateralTheory_DivDb_ConjugateIdempotents_trace_ne_zero
-- name    : LateralTheory.DivDb.ConjugateIdempotents.trace_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:25.456233+00:00
-- url     : https://prove2.me/theorems/38156a5c-5ebc-5221-84fa-0c3bf5b7bb47
-- title:
--   Conjugate Idempotents: trace ne zero
-- statement:
--   The Conjugate Idempotents construction uses the trace ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L10-L21

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.ConjugateIdempotents.trace_ne_zero [CharZero C] (P : Mat C N) (hP : IsIdempotentElem P) (h0 : P ≠ 0) :
    P.trace ≠ 0 := by sorry
