-- Prove2me | Theorems.hex_33.hex_69.Thm_LateralTheory_DivDb_ConjugateIdempotents_right_p
-- name    : LateralTheory.DivDb.ConjugateIdempotents.right_p
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:49:25.894194+00:00
-- url     : https://prove2.me/theorems/3369cfd7-56c3-5b8a-8951-c1962f7f6f9b
-- title:
--   Conjugate Idempotents: right p
-- statement:
--   The Conjugate Idempotents construction uses the right p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean#L26-L27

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

theorem LateralTheory.DivDb.ConjugateIdempotents.right_p {P Q α : Mat C N} (hP : IsIdempotentElem P) (h : Q * α * P = α) : α * P = α := by sorry
