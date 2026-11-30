-- Prove2me | Theorems.hex_2b.hex_1e.Thm_GlobalTheory_LKTrip_AfP_continuous_restr
-- name    : GlobalTheory.LKTrip.AfP.continuous_restr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:06.099651+00:00
-- url     : https://prove2.me/theorems/2b1ef024-1bd7-5fc2-82dc-a26fb6b95297
-- title:
--   Af P: continuous restr
-- statement:
--   The Af P construction uses the continuous restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousRestr.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousRestr.lean#L7-L11

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
open GlobalTheory GlobalTheory.LKTrip

theorem GlobalTheory.LKTrip.AfP.continuous_restr (p : ℕ) : Continuous (AfP.restr p) := by sorry
