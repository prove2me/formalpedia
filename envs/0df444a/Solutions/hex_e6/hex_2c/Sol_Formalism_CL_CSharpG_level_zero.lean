-- Prove2me | solution 1 for Formalism.CL.CSharpG.level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:49:33.182183+00:00
-- url     : https://prove2.me/submissions/c50a5627-1457-4cbd-92a1-4f194ad66038

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos
import Theorems.hex_9a.hex_b7.Thm_Formalism_CL_CSharpG_norm_p_inv
import Theorems.hex_ac.hex_77.Thm_Formalism_CL_CSharpG_uu_zero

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
theorem _root_.solution : Level p 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    rw [uu_zero, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [norm_p_inv]; simp
    · rw [norm_zero]; exact (rp_pos _).le
  · intro b hb
    rw [uu_zero, coeff_C_mul_X_pow, if_neg (by simp at hb; omega)]
  · rw [uu_zero, coeff_C_mul_X_pow, if_pos (by simp)]
  · left; rw [uu_zero, coeff_C_mul_X_pow, if_neg (by omega)]
end Formalism.CL.CSharpG
