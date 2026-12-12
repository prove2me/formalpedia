-- Prove2me | solution 2 for WignerRenyiHermite.t29_parabola_clifford_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:31:35.599684+00:00
-- url     : https://prove2.me/submissions/63a2cfd7-f219-4ac5-a172-10cef0ab39f5

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N : Int) :
    N * (N - 1) * 1 + N * 0 = (N - 1) * N := by
  apply poly_close N 0 0 0
    (.add (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.const 1)) (.mul (.var 0) (.const 0)))
    (.mul (.sub (.var 0) (.const 1)) (.var 0)) <;> rfl
