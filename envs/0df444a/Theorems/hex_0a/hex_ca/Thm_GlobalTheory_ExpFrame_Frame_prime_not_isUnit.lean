-- Prove2me | Theorems.hex_0a.hex_ca.Thm_GlobalTheory_ExpFrame_Frame_prime_not_isUnit
-- name    : GlobalTheory.ExpFrame.Frame.prime_not_isUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:54:45.162126+00:00
-- url     : https://prove2.me/theorems/0aca7f3b-15de-599f-bad7-9020bff51aa1
-- title:
--   Frame: prime not is Unit
-- statement:
--   The Frame construction uses the prime not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoeffRingPrimeNotIsUnit.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoeffRingPrimeNotIsUnit.lean#L6-L26

import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoeffRingPrimeNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame
open GlobalTheory GlobalTheory.ExpFrame

theorem GlobalTheory.ExpFrame.Frame.prime_not_isUnit : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N), F.Ok → ¬ IsUnit ((l : ℕ) : F.O) := by sorry
