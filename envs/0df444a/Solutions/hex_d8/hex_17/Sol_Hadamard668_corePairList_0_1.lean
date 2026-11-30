-- Prove2me | solution 1 for Hadamard668.corePairList_0_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:15.02357+00:00
-- url     : https://prove2.me/submissions/9d0242e6-55e7-49a2-a708-49a7b197c922

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 0 1 = true := by
  decide
end Hadamard668
