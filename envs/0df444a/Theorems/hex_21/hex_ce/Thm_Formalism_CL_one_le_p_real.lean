-- Prove2me | Theorems.hex_21.hex_ce.Thm_Formalism_CL_one_le_p_real
-- name    : Formalism.CL.one_le_p_real
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:14:29.202364+00:00
-- url     : https://prove2.me/theorems/21ce3c90-5115-445d-a0b7-689093e88c1d
-- title:
--   CL: one le p real
-- statement:
--   The CL construction uses the one le p real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L13-L13

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.one_le_p_real : (1 : ℝ) ≤ p := by sorry
