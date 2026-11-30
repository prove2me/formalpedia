-- Prove2me | Theorems.hex_11.hex_32.Thm_Formalism_CL_CSOddG_one_lt_p
-- name    : Formalism.CL.CSOddG.one_lt_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:01:17.228865+00:00
-- url     : https://prove2.me/theorems/11325973-f52e-4fa2-a0cf-0edea847b99f
-- title:
--   CSOdd G: one lt p
-- statement:
--   The CSOdd G construction uses the one lt p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L116-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L116-L116

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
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
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSOddG.one_lt_p : (1 : ℝ) < p := by sorry
