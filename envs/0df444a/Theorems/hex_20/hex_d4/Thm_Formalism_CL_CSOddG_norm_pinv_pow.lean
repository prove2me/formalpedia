-- Prove2me | Theorems.hex_20.hex_d4.Thm_Formalism_CL_CSOddG_norm_pinv_pow
-- name    : Formalism.CL.CSOddG.norm_pinv_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:41:58.607072+00:00
-- url     : https://prove2.me/theorems/20d40756-2a7c-4e0b-9cd0-fe04bcce703b
-- title:
--   CSOdd G: norm pinv pow
-- statement:
--   The CSOdd G construction uses the norm pinv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean#L113-L114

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

theorem Formalism.CL.CSOddG.norm_pinv_pow (k : ℕ) : ‖((p : ℚ_[p])⁻¹) ^ k‖ = (p : ℝ) ^ (k : ℤ) := by sorry
