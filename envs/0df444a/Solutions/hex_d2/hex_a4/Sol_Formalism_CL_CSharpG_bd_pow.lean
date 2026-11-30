-- Prove2me | solution 1 for Formalism.CL.CSharpG.bd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:41:16.762917+00:00
-- url     : https://prove2.me/submissions/13802002-944d-4908-9c18-63e9d46b091b

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_76.hex_63.Thm_Formalism_CL_CSharpG_bd_mul
import Theorems.hex_70.hex_d7.Thm_Formalism_CL_CSharpG_bd_one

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
namespace Formalism.CL.CSharpG
theorem _root_.solution {α c : ℝ} (hα : 0 ≤ α) {f : PowerSeries ℚ_[p]} (hf : Bd p α c f) :
    ∀ n : ℕ, Bd p α (n * c) (f ^ n)
  | 0 => by
    have e : ((0 : ℕ) : ℝ) * c = 0 := by simp
    rw [e, pow_zero]; exact bd_one hα
  | n + 1 => by
    have e : ((n + 1 : ℕ) : ℝ) * c = n * c + c := by push_cast; ring
    rw [e, pow_succ]; exact bd_mul (solution hα hf n) hf
end Formalism.CL.CSharpG
