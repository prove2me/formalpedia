-- Prove2me | solution 2 for DiscreteGroups.sglob.LConv.Comm.sub_finrank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:07.341052+00:00
-- url     : https://prove2.me/submissions/55a8f9dd-c0c3-479f-a454-e7df6072c967

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (S : Subalgebra ℂ (Module.End ℂ V)) [FiniteDimensional ℂ V] :
    finrank ℂ (Subalgebra.toSubmodule S) = finrank ℂ S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
