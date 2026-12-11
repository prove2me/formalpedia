-- Prove2me | solution 1 for BarbaEhlichWojtas.t26_n15_beats_weighing_w15_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:54:09.753192+00:00
-- url     : https://prove2.me/submissions/180683c4-ef08-41a0-a988-a63743b10ed8

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution :
    -- O_15^* has L4 = 57/50 = 1.14, beating W(15,9) (5/3) and O_7^* (~1.2047)
    (57 : Int) * 3 < 5 * 50 ∧ (57 : Int) * 9 < 11 * 50 ∧ (57 : Int) * 5 < 6 * 50 := by
  decide
