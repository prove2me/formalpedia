-- Prove2me | solution 1 for TunnellMap.Examples41.fibreCheck41_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:37:11.659675+00:00
-- url     : https://prove2.me/submissions/0e2c8d8e-27a9-4075-9aa3-9299144fa57a

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
namespace TunnellMap.Examples41
theorem _root_.solution : (bRepList 41).all fibreCheck41 = true := by
  decide +kernel
end TunnellMap.Examples41
