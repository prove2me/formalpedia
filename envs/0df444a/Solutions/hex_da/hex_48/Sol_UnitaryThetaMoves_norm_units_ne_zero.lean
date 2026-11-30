-- Prove2me | solution 1 for UnitaryThetaMoves.norm_units_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:30.653938+00:00
-- url     : https://prove2.me/submissions/1a3907b2-5765-4300-91b1-4789fef3f6a4

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
namespace UnitaryThetaMoves
theorem _root_.solution (x : Cˣ) : ‖(x : C)‖ ≠ 0 := norm_ne_zero_iff.mpr x.ne_zero
end UnitaryThetaMoves
