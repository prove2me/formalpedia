-- Prove2me | Theorems.hex_25.hex_87.Thm_Formalism_CL_CSharp_coeff_Zp_pow
-- name    : Formalism.CL.CSharp.coeff_Zp_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:39:39.088094+00:00
-- url     : https://prove2.me/theorems/2587bf97-d657-46c7-b447-8197de6edc15
-- title:
--   CSharp: coeff Zp pow
-- statement:
--   The CSharp construction uses the coeff Zp pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean#L22-L29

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

theorem Formalism.CL.CSharp.coeff_Zp_pow (n m : ℕ) : (Zp p ^ n).coeff m =
    if (p - 1) * n ≤ m then (p : ℚ_[p])⁻¹ ^ n *
      ((-(p : ℚ_[p])) ^ (n - (m - (p - 1) * n)) * (n.choose (m - (p - 1) * n) : ℚ_[p]))
    else 0 := by sorry
