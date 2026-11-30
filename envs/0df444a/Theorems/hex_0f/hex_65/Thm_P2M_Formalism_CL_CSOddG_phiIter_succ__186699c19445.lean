-- Prove2me | Theorems.hex_0f.hex_65.Thm_P2M_Formalism_CL_CSOddG_phiIter_succ__186699c19445
-- name    : P2M_Formalism_CL_CSOddG_phiIter_succ__186699c19445
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:39:44.926053+00:00
-- url     : https://prove2.me/theorems/0f655701-c3da-4b71-88e7-35b673b131b7
-- title:
--   P2 M Formalism CL CSOdd G phi Iter succ  186699c19445: P2 M Formalism CL CSOdd G phi Iter succ  186699c19445
-- statement:
--   The P2 M Formalism CL CSOdd G phi Iter succ  186699c19445 construction uses the P2 M Formalism CL CSOdd G phi Iter succ  186699c19445 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L28-L29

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

theorem P2M_Formalism_CL_CSOddG_phiIter_succ__186699c19445 (g : ℕ) : phiIter p (g + 1) = (phiPoly p).comp (phiIter p g) := by sorry

alias «Formalism».«CL».«CSOddG».«phiIter_succ'» := P2M_Formalism_CL_CSOddG_phiIter_succ__186699c19445
