-- Prove2me | solution 1 for Conway99Terwilliger.order3_f3_k3_orbits_allowed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:24:23.413697+00:00
-- url     : https://prove2.me/submissions/94ba9e9a-d15d-4152-8fc8-9c7c12b6912a

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    let valid (a : Nat) : Bool :=
      let b := 32 - a
      let c1 : Int := 3 * (4 * (b : Int) - 3 * (a : Int))
      (a ≤ 27) && (b ≤ 22) && (0 ≤ c1) && (c1 ≤ 96) && (c1.toNat / 3 ≤ 16)
    ((List.range 28).filter valid) = [16, 17, 18] := by decide
