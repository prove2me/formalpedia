-- Prove2me | Theorems.hex_39.hex_9d.Thm_GlobalTheory_T_continuous_afP_restr
-- name    : GlobalTheory.T.continuous_afP_restr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:17:44.140834+00:00
-- url     : https://prove2.me/theorems/399d88eb-8c78-5327-b574-2e6f1ca9e183
-- title:
--   T: continuous af P restr
-- statement:
--   The T construction uses the continuous af P restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousRestrStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousRestrStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestr
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_09.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_afP_restr : ∀ (p : ℕ), Continuous (GlobalTheory.LKTrip.AfP.restr p) := by sorry
