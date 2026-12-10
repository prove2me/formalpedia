-- Prove2me | solution 1 for CurvedGaugeTricklingDown.etf_universal_exact_saturation_lower
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:08:04.074228+00:00
-- url     : https://prove2.me/submissions/6058a3c6-1226-4ad1-a4ef-3c06307b9f9f

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (n rho1 rho2 : Int)
    (hprod : rho1 * rho2 = -(n - 1)) :
    let m := n - 1
    let d := n - 2
    (-rho1) * rho2 * rho2 + d * m * rho2 - m * m * rho2 = 0 := by
  have h1 : (-rho1) * rho2 = n - 1 := by grind
  have h2 : (-rho1) * rho2 * rho2 = (n - 1) * rho2 := by rw [h1]
  grind
