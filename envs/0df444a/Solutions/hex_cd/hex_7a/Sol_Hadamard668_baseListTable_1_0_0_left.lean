-- Prove2me | solution 1 for Hadamard668.baseListTable_1_0_0_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:02:21.30037+00:00
-- url     : https://prove2.me/submissions/84512250-e4b6-4fd2-9454-54f0aae81e62

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution :
    baseListTable 1 0 0 false = baseExpectedTable 1 0 0 false := by
  decide
end Hadamard668
