-- Prove2me | solution 3 for TunnellMap.Examples41.a_total_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:56.969397+00:00
-- url     : https://prove2.me/submissions/a3be6c0a-0a8b-43d6-9361-069119badb47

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold aRepresentations41.card; first | rfl | omega | ring | norm_num | simp_all | grind)
