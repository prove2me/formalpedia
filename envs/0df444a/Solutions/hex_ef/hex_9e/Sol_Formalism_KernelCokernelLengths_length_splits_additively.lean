-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.length_splits_additively
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:49:43.14236+00:00
-- url     : https://prove2.me/submissions/661e5f58-95a6-49e5-8c07-8bbb76925dd0

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
import Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.LenSplit := by
  intro O _ R _ _ π R' R'' h
  exact Formalism.KernelCokernelLengths.LengthSplittingLemmas.main O R π R' R'' h
end Formalism.KernelCokernelLengths
