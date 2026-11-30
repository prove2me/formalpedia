-- Prove2me | solution 1 for TunnellMap.Examples41.aResidualTriples_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:16:52.910299+00:00
-- url     : https://prove2.me/submissions/4eae7be3-fd87-4b3c-b264-ee1de0e985fc

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    aResidualTriples 41 =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨0, -3, -1⟩, ⟨0, -3, 1⟩,
       ⟨0, 3, -1⟩, ⟨0, 3, 1⟩, ⟨4, -3, 0⟩, ⟨4, 3, 0⟩] := by
  decide +kernel
end TunnellMap.Examples41
