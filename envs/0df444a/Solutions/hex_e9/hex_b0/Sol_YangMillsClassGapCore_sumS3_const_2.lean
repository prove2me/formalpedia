-- Prove2me | solution 2 for YangMillsClassGapCore.sumS3_const
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:26.705326+00:00
-- url     : https://prove2.me/submissions/953fa761-7275-44c3-b102-91112a2fc0ea

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (c : Int) : sumS3 (fun _ => c) = 6 * c := by
  show c + c + c + c + c + c = 6 * c
  omega
