-- Prove2me | solution 1 for Airr_8BJV10.qsqrt13_norm_q7_kills_all_except_2_3_7_13_17
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:35:41.100799+00:00
-- url     : https://prove2.me/submissions/e499536d-a9e8-455a-84ec-0a89cc2094d5

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    (∀ i : Fin 11,
      let t : Int := (i.val : Int) - 5
      let v := (t ^ 2 - 13).natAbs
      v = 3 ∨ v = 4 ∨ v = 9 ∨ v = 12 ∨ v = 13) ∧
    ((8 : Int) ^ 2 - 13 = 3 * 17) := by
  decide
