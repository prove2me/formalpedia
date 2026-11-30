-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:20.587219+00:00
-- url     : https://prove2.me/submissions/36254945-d1ae-4175-9dac-ec05305299d2

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution (c : ℕ) (hc : 1 ≤ c) : IsUnit (c : AEf I) := by
  have h0 : (c : I.F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := h0.isUnit.map (algebraMap I.F (AEf I))
  rwa [map_natCast] at this
end PI.IwaMeasEx.AfT
