-- Prove2me | solution 1 for Hadamard668.leftRowList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:22:37.87671+00:00
-- url     : https://prove2.me/submissions/eb4de93b-9964-4062-8ce6-a012a18432d9

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a : Nat} (ha : a < 4) :
    (leftRowList a).length = 4 := by
  interval_cases a <;> decide
end Hadamard668
