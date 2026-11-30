-- Prove2me | solution 1 for Hadamard668.baseListTable_0_0_2_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T19:58:12.443535+00:00
-- url     : https://prove2.me/submissions/ebca68b9-0141-4bef-afb4-dbc6e582a17c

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
    baseListTable 0 0 2 false = baseExpectedTable 0 0 2 false := by
  decide
end Hadamard668
