-- Prove2me | solution 1 for TunnellMap.Examples41.incidentStream_s2_targets_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:25.36821+00:00
-- url     : https://prove2.me/submissions/0ada46f0-f971-4823-ab27-d6fc23f905d0

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Theorems.hex_88.hex_81.Thm_TunnellMap_Examples41_fullTrace_targets_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (incidentStream pos41 s2 (framesExec squarefree41 s2)).map
        (orbitTargetLift pos41) =
      [residualTargetLift t1, residualTargetLift t4, residualTargetLift t2,
       residualTargetLift t3] := by
  rw [← fullTrace_target_eq_incidentStream pos41]
  exact fullTrace_targets_41.2.1
end TunnellMap.Examples41
