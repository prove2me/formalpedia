-- Prove2me | solution 1 for BarbaEhlichWojtas.t23_hadamard_core_n3_n15_n35_rationals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:53:25.388228+00:00
-- url     : https://prove2.me/submissions/e2f865a4-5d64-4fc3-bce4-88d5cbf4191f

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- s=1 (N=3): 11/9; s=4 (N=15): 57/50; s=9 (N=35): 475/441
    (1 * 1 * 1 + 2 * 16) * 9 = 11 * 27 ∧
    (4 * 7 * 81 + 2 * 6561) * 50 = 57 * 4 * 3375 ∧
    (9 * 17 * 625 + 2 * 160000) * 441 = 475 * 9 * 42875 := by
  decide
