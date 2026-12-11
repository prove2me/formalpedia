-- Prove2me | solution 2 for ExteriorOperatorJensen.bernoulli_second_deriv_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:13:34.045993+00:00
-- url     : https://prove2.me/submissions/406814df-499c-4e12-97be-a10c32ce16cc

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (x : Int) (hx : 0 ≤ x) :
    1 - x ≤ 1 := by
  omega
