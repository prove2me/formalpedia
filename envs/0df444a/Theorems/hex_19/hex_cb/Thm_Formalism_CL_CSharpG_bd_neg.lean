-- Prove2me | Theorems.hex_19.hex_cb.Thm_Formalism_CL_CSharpG_bd_neg
-- name    : Formalism.CL.CSharpG.bd_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:09.248303+00:00
-- url     : https://prove2.me/theorems/19cbf5da-ab4c-5407-8ddf-c8dab2060fa1
-- title:
--   CSharp G: bd neg
-- statement:
--   The CSharp G construction uses the bd neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L57-L58

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharpG.bd_neg {α c : ℝ} {f : PowerSeries ℚ_[p]} (hf : Bd p α c f) : Bd p α c (-f) := by sorry
