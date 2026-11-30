-- Prove2me | Theorems.hex_36.hex_16.Thm_Formalism_CL_CSOddG_Z_pow_top
-- name    : Formalism.CL.CSOddG.Z_pow_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:41:51.43815+00:00
-- url     : https://prove2.me/theorems/361656d5-b07f-4060-9899-8ad0ff2c47a6
-- title:
--   CSOdd G: Z pow top
-- statement:
--   The CSOdd G construction uses the Z pow top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L97-L99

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

theorem Formalism.CL.CSOddG.Z_pow_top (g r : ℕ) : ((U p g - 1) ^ r).coeff (p ^ g * r) = ((p : ℚ_[p])⁻¹) ^ r := by sorry
