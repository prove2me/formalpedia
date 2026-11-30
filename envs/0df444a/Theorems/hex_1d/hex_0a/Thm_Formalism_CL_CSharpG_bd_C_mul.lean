-- Prove2me | Theorems.hex_1d.hex_0a.Thm_Formalism_CL_CSharpG_bd_C_mul
-- name    : Formalism.CL.CSharpG.bd_C_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:37:06.717531+00:00
-- url     : https://prove2.me/theorems/1d0a727c-0aeb-444f-9f0f-1b5aaa4744e6
-- title:
--   CSharp G: bd C mul
-- statement:
--   The CSharp G construction uses the bd C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean#L64-L69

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

theorem Formalism.CL.CSharpG.bd_C_mul {α c e : ℝ} {a : ℚ_[p]} {f : PowerSeries ℚ_[p]} (ha : ‖a‖ ≤ (p:ℝ) ^ e)
    (hf : Bd p α c f) : Bd p α (c + e) (C a * f) := by sorry
