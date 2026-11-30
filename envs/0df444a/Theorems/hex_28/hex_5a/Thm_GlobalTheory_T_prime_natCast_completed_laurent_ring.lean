-- Prove2me | Theorems.hex_28.hex_5a.Thm_GlobalTheory_T_prime_natCast_completed_laurent_ring
-- name    : GlobalTheory.T.prime_natCast_completed_laurent_ring
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:11.759829+00:00
-- url     : https://prove2.me/theorems/285ab177-95dc-49ac-8125-4fe3a4074550
-- title:
--   T: prime nat Cast completed laurent ring
-- statement:
--   The T construction uses the prime nat Cast completed laurent ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrime
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_natCast_completed_laurent_ring : ∀ (p : ℕ) [Fact p.Prime], Prime (p : O0 p) := by sorry
