-- Prove2me | solution 1 for BornRigidity.d4_simplex_finite_degrees
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:35:37.307947+00:00
-- url     : https://prove2.me/submissions/da0e272a-a10b-4288-91f3-22bcff4c3198

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    let gs := gSimp4Seq 10
    let target := qNorm 22018975 7340032
    listGetQ gs 0 == qOfNat 16 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 6 == target ∧
    (List.range 9).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  decide
