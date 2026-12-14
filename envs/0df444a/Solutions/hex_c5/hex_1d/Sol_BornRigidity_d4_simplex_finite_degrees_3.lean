-- Prove2me | solution 3 for BornRigidity.d4_simplex_finite_degrees
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:19:00.949354+00:00
-- url     : https://prove2.me/submissions/56aaac30-ddbf-449a-97d9-841d3599781d

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gs := gSimp4Seq 10
    let target := qNorm 22018975 7340032
    listGetQ gs 0 == qOfNat 16 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 6 == target ∧
    (List.range 9).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  first | rfl | decide
