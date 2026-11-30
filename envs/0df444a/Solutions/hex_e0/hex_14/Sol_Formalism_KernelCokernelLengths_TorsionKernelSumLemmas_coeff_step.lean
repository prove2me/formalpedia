-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.coeff_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:19:28.571439+00:00
-- url     : https://prove2.me/submissions/306ca5fe-4374-4c9c-9294-d10a0e4e7809

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
theorem _root_.solution (ℓ : O) (p : PowerSeries O) (i : ℕ) :
    coeff i p = coeff (i + 1) ((X - C ℓ) * p) + ℓ * coeff (i + 1) p := by
  rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul]
  ring
end Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
