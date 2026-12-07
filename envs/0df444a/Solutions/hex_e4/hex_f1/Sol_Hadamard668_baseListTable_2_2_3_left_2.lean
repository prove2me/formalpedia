-- Prove2me | solution 2 for Hadamard668.baseListTable_2_2_3_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:59.930673+00:00
-- url     : https://prove2.me/submissions/907c8acb-7df8-4462-b30c-d5d7fc456ce4

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 2 2 3 false = baseExpectedTable 2 2 3 false := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
