-- Prove2me | solution 1 for Hadamard668.corePairList_2_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:58:18.269799+00:00
-- url     : https://prove2.me/submissions/f268b95b-35bc-4b4b-bf5e-929335e9331b

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution : corePairCheckList 2 2 = true := by
  decide
end Hadamard668
