-- Prove2me | solution 1 for Width3Beyond3Tenths.thm41_degenerate_and_case3A_floors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:31:31.188544+00:00
-- url     : https://prove2.me/submissions/1cf37f5f-135a-48a1-92b4-aa52e525d394

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution :
    (1 : Int) * 10000 > 3045 * 3 ∧ (2 : Int) * 10000 > 3045 * 5 ∧ (1 : Int) * 10000 > 3045 * 2 :=
  ⟨by omega, by omega, by omega⟩
