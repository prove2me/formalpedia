-- Prove2me | solution 2 for WignerRenyiHermite.t25_rank_r_trace_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:30:33.447341+00:00
-- url     : https://prove2.me/submissions/d01b5e6b-a658-49b9-a1b2-e3272f73cb82

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_ee.hex_12.Thm_WignerRenyiHermite_poly_close

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (d r : Int) :
    (d - 2 * r) ^ 2 - 1 = (d - 2 * r - 1) * (d - 2 * r + 1) := by
  apply poly_close d r 0 0
    (.sub (.pow (.sub (.var 0) (.mul (.const 2) (.var 1))) 2) (.const 1))
    (.mul (.sub (.sub (.var 0) (.mul (.const 2) (.var 1))) (.const 1))
          (.add (.sub (.var 0) (.mul (.const 2) (.var 1))) (.const 1))) <;> rfl
