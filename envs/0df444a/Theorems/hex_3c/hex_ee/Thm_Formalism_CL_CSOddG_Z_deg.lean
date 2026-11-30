-- Prove2me | Theorems.hex_3c.hex_ee.Thm_Formalism_CL_CSOddG_Z_deg
-- name    : Formalism.CL.CSOddG.Z_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:37:41.955705+00:00
-- url     : https://prove2.me/theorems/3ceea70b-8e73-4cbb-a495-0886df0e8411
-- title:
--   CSOdd G: Z deg
-- statement:
--   The CSOdd G construction uses the Z deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L94-L95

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

theorem Formalism.CL.CSOddG.Z_deg (g : ℕ) : (U p g - 1).natDegree ≤ p ^ g := by sorry
