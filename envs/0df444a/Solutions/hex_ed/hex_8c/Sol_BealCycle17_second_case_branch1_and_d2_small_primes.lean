-- Prove2me | solution 1 for BealCycle17.second_case_branch1_and_d2_small_primes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:20:55.136031+00:00
-- url     : https://prove2.me/submissions/3d0ea173-aa01-4ea4-aa36-d384bde86d1d

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    primesUnder100No7.length = 22 ∧
    collisions196Under100 = [19, 43, 71] ∧
    collisions392fUnder100 = [] := by
  decide
