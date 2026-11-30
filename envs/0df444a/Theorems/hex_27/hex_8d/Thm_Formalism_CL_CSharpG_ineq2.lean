-- Prove2me | Theorems.hex_27.hex_8d.Thm_Formalism_CL_CSharpG_ineq2
-- name    : Formalism.CL.CSharpG.ineq2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:40:49.833092+00:00
-- url     : https://prove2.me/theorems/278d14a5-d664-467b-bbdd-54d476ad8b65
-- title:
--   CSharp G: ineq2
-- statement:
--   The CSharp G construction uses the ineq2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L285-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L285-L285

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

theorem Formalism.CL.CSharpG.ineq2 (N A : ℕ) (hN : 1 ≤ N) : (N - 1) + A ≤ (A + N) - 1 := by sorry
