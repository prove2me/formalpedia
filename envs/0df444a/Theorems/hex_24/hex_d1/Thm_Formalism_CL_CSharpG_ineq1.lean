-- Prove2me | Theorems.hex_24.hex_d1.Thm_Formalism_CL_CSharpG_ineq1
-- name    : Formalism.CL.CSharpG.ineq1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:16.636418+00:00
-- url     : https://prove2.me/theorems/24d14863-0e60-5ece-ba55-1058275c34ad
-- title:
--   CSharp G: ineq1
-- statement:
--   The CSharp G construction uses the ineq1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L284-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L284-L284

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

theorem Formalism.CL.CSharpG.ineq1 (N A : ℕ) (hA : 1 ≤ A) : N + (A - 1) ≤ (A + N) - 1 := by sorry
