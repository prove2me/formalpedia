-- Prove2me | solution 2 for TunnellMap.Examples41.a_total_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:45.907729+00:00
-- url     : https://prove2.me/submissions/d4448279-be15-4e24-8ec2-73ce80a1edb6

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution : aRepresentations41.card = 16 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
