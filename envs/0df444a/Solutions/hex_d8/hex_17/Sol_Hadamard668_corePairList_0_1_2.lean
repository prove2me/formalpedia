-- Prove2me | solution 2 for Hadamard668.corePairList_0_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:24.956581+00:00
-- url     : https://prove2.me/submissions/5d3dc6b5-578f-48ba-8ecd-28e78ba5ea9e

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 0 1 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
