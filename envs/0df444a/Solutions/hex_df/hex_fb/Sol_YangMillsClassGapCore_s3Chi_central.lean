-- Prove2me | solution 1 for YangMillsClassGapCore.s3Chi_central
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:35:59.907195+00:00
-- url     : https://prove2.me/submissions/046daeb8-db56-4f96-a4ee-31b8aca242df

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (i : S3Irrep) (u q : S3) :
    s3Chi i (conj s3Group u q) = s3Chi i q := by
  cases i <;> cases u <;> cases q <;> rfl
