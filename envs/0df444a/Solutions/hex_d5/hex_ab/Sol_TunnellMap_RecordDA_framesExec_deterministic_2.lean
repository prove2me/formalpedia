-- Prove2me | solution 2 for TunnellMap.RecordDA.framesExec_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:33.128051+00:00
-- url     : https://prove2.me/submissions/94d98bca-0f02-4102-8f32-210b5b35b430

import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
theorem solution (hsq hsq' : Squarefree n) :
    framesExec hsq = framesExec hsq' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
