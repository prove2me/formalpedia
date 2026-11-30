-- Prove2me | solution 1 for TunnellMap.Examples41.fibreCheck41_holds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:44:53.384212+00:00
-- url     : https://prove2.me/submissions/c6f18d35-cf7a-4ad0-87b8-e5d0f013a238

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Theorems.hex_e0.hex_51.Thm_TunnellMap_Examples41_fibreCheck41_all
import Theorems.hex_36.hex_42.Thm_TunnellMap_mem_bRepList


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
namespace TunnellMap.Examples41
theorem _root_.solution (p : BRep 41) : fibreCheck41 p = true :=
  List.all_eq_true.mp fibreCheck41_all p (mem_bRepList p)
end TunnellMap.Examples41
