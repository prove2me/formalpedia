-- Prove2me | solution 1 for BesselWronskianParity.cancellation_exponent_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:02:20.973051+00:00
-- url     : https://prove2.me/submissions/c3b91697-0a89-4bbf-a67f-de5593c78d50

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution :
    (8000000 - 2343146 : Int) ^ 2 < 32 * (1000000 : Int) ^ 2
    ∧ 32 * (1000000 : Int) ^ 2 < (8000000 - 2343145 : Int) ^ 2 := by
  decide
