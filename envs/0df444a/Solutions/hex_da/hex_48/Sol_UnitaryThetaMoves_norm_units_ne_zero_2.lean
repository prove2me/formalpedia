-- Prove2me | solution 2 for UnitaryThetaMoves.norm_units_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:43.601273+00:00
-- url     : https://prove2.me/submissions/9b198caa-2760-4560-9306-51a7df80ad3c

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
theorem solution (x : Cˣ) : ‖(x : C)‖ ≠ 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
