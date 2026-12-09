-- Prove2me | solution 1 for YangMillsClassGapCore.sumS3_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:45:18.086492+00:00
-- url     : https://prove2.me/submissions/13872697-f720-439a-9ba7-67fd2bbdb19d

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (c : Int) : sumS3 (fun _ => c) = 6 * c := by
  unfold sumS3
  dsimp only
  omega
