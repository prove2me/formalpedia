-- Prove2me | solution 2 for OV87.pg32_regular_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:38:32.553263+00:00
-- url     : https://prove2.me/submissions/39ce0901-23c5-4d33-b1ec-e249fa48a1d8

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    (List.range 15).all (fun i => popcount15 (incMask i) == 7) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
