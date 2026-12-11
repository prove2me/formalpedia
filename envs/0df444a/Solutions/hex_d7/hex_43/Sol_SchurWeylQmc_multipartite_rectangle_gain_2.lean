-- Prove2me | solution 2 for SchurWeylQmc.multipartite_rectangle_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:10:52.64052+00:00
-- url     : https://prove2.me/submissions/db0fdac5-ff26-49b8-9921-e2fe74fd667e

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (a r : Int) :
    r * (a * (a - 1)) - (r * (a * (a - 1)) - a * (r * (r - 1))) = a * r * (r - 1) := by
  grind
