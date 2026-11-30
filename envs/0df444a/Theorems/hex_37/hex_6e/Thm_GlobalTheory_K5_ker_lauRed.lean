-- Prove2me | Theorems.hex_37.hex_6e.Thm_GlobalTheory_K5_ker_lauRed
-- name    : GlobalTheory.K5.ker_lauRed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:44:54.230801+00:00
-- url     : https://prove2.me/theorems/376e3152-ea0e-4788-babd-a3e3d5c07af2
-- title:
--   K5: ker lau Red
-- statement:
--   The K5 construction uses the ker lau Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompletedLaurentQuotPrimeEquivLaurentFp.lean#L25-L49

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.ker_lauRed (p : ℕ) [Fact p.Prime] : RingHom.ker (lauRed p) = pI p := by sorry
