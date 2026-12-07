-- Prove2me | solution 2 for Hadamard668.topListTable_0_0_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:59.938307+00:00
-- url     : https://prove2.me/submissions/a78afc9d-8d22-477d-8cbf-233de59b4fa9

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 0 0 2 = topExpectedTable 0 0 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
