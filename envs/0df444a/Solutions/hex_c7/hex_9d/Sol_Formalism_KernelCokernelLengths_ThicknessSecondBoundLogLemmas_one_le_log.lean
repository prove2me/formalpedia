-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas.one_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:38:36.388516+00:00
-- url     : https://prove2.me/submissions/44f25835-0868-4e60-bf60-401e8ad08260

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
namespace Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
theorem _root_.solution (ℓ : ℕ) (hℓ : 11 ≤ ℓ) : 1 ≤ Real.log (ℓ : ℝ) := by
  have h : (11 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
end Formalism.KernelCokernelLengths.ThicknessSecondBoundLogLemmas
