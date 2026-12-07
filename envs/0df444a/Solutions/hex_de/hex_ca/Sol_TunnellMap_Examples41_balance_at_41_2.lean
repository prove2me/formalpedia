-- Prove2me | solution 2 for TunnellMap.Examples41.balance_at_41
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:27.798943+00:00
-- url     : https://prove2.me/submissions/96a8ed0d-d0fb-476a-be7e-04aa5cde2200

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution :
    bRepresentations41.card = 2 * aRepresentations41.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
