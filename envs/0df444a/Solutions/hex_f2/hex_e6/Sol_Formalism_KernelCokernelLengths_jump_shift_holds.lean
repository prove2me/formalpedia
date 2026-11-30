-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.jump_shift_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:54.602734+00:00
-- url     : https://prove2.me/submissions/82008fe4-fcab-4487-9eb2-57104177f92a

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_7d.hex_a5.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_JumpShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : JumpShift := by
  intro s S η t a ht
  refine ⟨fun h1 h2 => ⟨by omega, by omega⟩, fun h1 h2 => ⟨by omega, by omega⟩, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
end Formalism.KernelCokernelLengths
