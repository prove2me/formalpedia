-- Prove2me | solution 1 for Hadamard668.corePairList_2_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:59:10.714875+00:00
-- url     : https://prove2.me/submissions/49f23193-f34e-4660-a85b-af233bd6f2f4

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 2 3 = true := by
  decide
end Hadamard668
