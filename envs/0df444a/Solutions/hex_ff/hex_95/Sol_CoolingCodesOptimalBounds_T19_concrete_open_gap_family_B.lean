-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T19_concrete_open_gap_family_B
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:48:12.747109+00:00
-- url     : https://prove2.me/submissions/f9ce66ac-146c-40eb-aa22-55d0ed2fc0e6

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution :
    zClosedForm 8 8 = 1 ∧ 8 - 3 ≤ 7 ∧ 7 < (8 - 3) * ((8 - 2) / 3) - 1 ∧
    zClosedForm 9 9 = 1 ∧ 9 - 3 ≤ 8 ∧ 8 < (9 - 3) * ((9 - 2) / 3) - 1 ∧
    zClosedForm 10 10 = 1 ∧ 10 - 3 ≤ 9 ∧ 9 < (10 - 3) * ((10 - 2) / 3) - 1 ∧
    zClosedForm 11 11 = 1 ∧ 11 - 3 ≤ 10 ∧ 10 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 11 22 = 2 ∧ 11 - 3 ≤ 21 ∧ 21 < (11 - 3) * ((11 - 2) / 3) - 1 := by
  decide
