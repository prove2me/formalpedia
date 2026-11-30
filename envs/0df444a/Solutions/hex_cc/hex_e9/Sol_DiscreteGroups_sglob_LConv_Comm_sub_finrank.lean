-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.sub_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:11.597473+00:00
-- url     : https://prove2.me/submissions/4b7f9d28-a3e8-4967-a3e3-1bd59c790d38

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
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution (S : Subalgebra ℂ (Module.End ℂ V)) [FiniteDimensional ℂ V] :
    finrank ℂ (Subalgebra.toSubmodule S) = finrank ℂ S := by
  first
  | exact Subalgebra.finrank_toSubmodule S
  | rfl
end DiscreteGroups.sglob.LConv.Comm
