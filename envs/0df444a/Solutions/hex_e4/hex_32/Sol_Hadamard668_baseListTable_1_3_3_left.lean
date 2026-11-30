-- Prove2me | solution 1 for Hadamard668.baseListTable_1_3_3_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:07:31.288821+00:00
-- url     : https://prove2.me/submissions/2b2ed8ab-8764-44eb-a627-1d3eb1d14740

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
    baseListTable 1 3 3 false = baseExpectedTable 1 3 3 false := by
  decide
end Hadamard668
