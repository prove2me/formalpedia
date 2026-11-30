-- Prove2me | Theorems.hex_34.hex_46.Thm_Formalism_CL_CSharp_coeff_Zp_pow_lt
-- name    : Formalism.CL.CSharp.coeff_Zp_pow_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:52:14.149185+00:00
-- url     : https://prove2.me/theorems/3446fe69-3f89-51ca-ad52-8839b19662f1
-- title:
--   CSharp: coeff Zp pow lt
-- statement:
--   The CSharp construction uses the coeff Zp pow lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L53-L60

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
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
open Formalism.CL.CSharp
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.CSharp.coeff_Zp_pow_lt (r n : ℕ) (hn : n < r) : (Zp p ^ n).coeff (p * r) = 0 := by sorry
