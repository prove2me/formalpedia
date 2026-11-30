-- Prove2me | solution 1 for TunnellMap.Examples41.fibres_41_two_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:42:07.486626+00:00
-- url     : https://prove2.me/submissions/e750bb5f-be22-45bf-a6bc-4239576af5f0

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    sourceDirect41a ≠ sourceDirect41b ∧ sourceResidual41a ≠ sourceResidual41b := by
  constructor <;> decide
end TunnellMap.Examples41
