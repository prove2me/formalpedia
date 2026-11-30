-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas.P_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:35:07.424841+00:00
-- url     : https://prove2.me/submissions/a48a3dc1-4f07-41ab-ac44-67dd097594b3

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
namespace Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
theorem _root_.solution {s : ℝ} (hs : 0 ≤ s) : 25 ≤ P s := by
  unfold P
  nlinarith [pow_nonneg hs 2, pow_nonneg hs 3]
end Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas
