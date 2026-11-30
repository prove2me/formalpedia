-- Prove2me | Theorems.hex_3c.hex_7e.Thm_GlobalTheory_K5_Basic_exists_not_prime_pow_dvd_completedLaurent
-- name    : GlobalTheory.K5.Basic.exists_not_prime_pow_dvd_completedLaurent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:32.1859+00:00
-- url     : https://prove2.me/theorems/3c7e931c-d4ee-48c7-9063-47b20552287d
-- title:
--   Basic: exists not prime pow dvd completed Laurent
-- statement:
--   The Basic construction uses the exists not prime pow dvd completed Laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurent.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurent.lean#L8-L21

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_19.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic

theorem GlobalTheory.K5.Basic.exists_not_prime_pow_dvd_completedLaurent (p : ℕ) [Fact p.Prime] (x : O0 p) (hx : x ≠ 0) :
    ∃ a : ℕ, ¬ (p : O0 p) ^ a ∣ x := by sorry
