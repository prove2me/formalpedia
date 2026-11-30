-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.coef_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:54:33.683087+00:00
-- url     : https://prove2.me/submissions/2eb5dd7e-59aa-44ca-b9ce-f033db9b585a

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter
namespace Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
theorem _root_.solution (x : ℝ) (hx : 11 ≤ x) : 0 ≤ (2 * x - 1) / (x - 1) ^ 2 := by
  exact div_nonneg (by linarith) (sq_nonneg _)
end Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
