-- Prove2me | Theorems.hex_29.hex_88.Thm_Formalism_CL_CSharpG_aux_mul
-- name    : Formalism.CL.CSharpG.aux_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:37:10.050578+00:00
-- url     : https://prove2.me/theorems/2988dd0c-98e5-4d7d-9388-116116b8b57f
-- title:
--   CSharp G: aux mul
-- statement:
--   The CSharp G construction uses the aux mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L118-L121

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

theorem Formalism.CL.CSharpG.aux_mul (n Q : ℕ) (hn : 1 ≤ n) : n * Q = (n - 1) * Q + Q := by sorry
