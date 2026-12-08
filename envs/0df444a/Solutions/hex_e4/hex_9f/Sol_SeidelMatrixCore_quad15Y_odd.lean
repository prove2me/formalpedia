-- Prove2me | solution 1 for SeidelMatrixCore.quad15Y_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:04:08.576299+00:00
-- url     : https://prove2.me/submissions/69cb40a4-7302-41c8-9f4e-53d113f8dbe2

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
import Theorems.hex_47.hex_20.Thm_SeidelMatrixCore_quad15Y_odd_pair

open SeidelMatrixCore

theorem solution (m : Nat) (hm : 1 ≤ m) :
    quad15Y m % 2 = 1 := by
  rcases m with _ | k
  · omega
  · exact (quad15Y_odd_pair k).1
