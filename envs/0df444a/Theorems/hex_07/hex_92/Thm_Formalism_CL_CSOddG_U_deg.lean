-- Prove2me | Theorems.hex_07.hex_92.Thm_Formalism_CL_CSOddG_U_deg
-- name    : Formalism.CL.CSOddG.U_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:37:25.615061+00:00
-- url     : https://prove2.me/theorems/0792be3e-4e91-525b-96d4-f408b0a507fc
-- title:
--   CSOdd G: U deg
-- statement:
--   The CSOdd G construction uses the U deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L51-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L51-L92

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

theorem Formalism.CL.CSOddG.U_deg (g : ℕ) : (U p g).natDegree ≤ p ^ g ∧ (U p g).coeff (p ^ g) = (p : ℚ_[p])⁻¹ := by sorry
