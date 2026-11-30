-- Prove2me | Theorems.hex_45.hex_71.Thm_Formalism_CL_CSharpG_one_lt_p
-- name    : Formalism.CL.CSharpG.one_lt_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:39:12.967616+00:00
-- url     : https://prove2.me/theorems/4571900b-6828-48d6-854e-686dd17a6b2d
-- title:
--   CSharp G: one lt p
-- statement:
--   The CSharp G construction uses the one lt p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L19-L19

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

theorem Formalism.CL.CSharpG.one_lt_p : (1 : ℝ) < p := by sorry
