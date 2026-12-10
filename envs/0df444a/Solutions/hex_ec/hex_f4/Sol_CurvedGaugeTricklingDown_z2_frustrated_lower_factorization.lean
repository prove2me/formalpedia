-- Prove2me | solution 1 for CurvedGaugeTricklingDown.z2_frustrated_lower_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:06:51.041717+00:00
-- url     : https://prove2.me/submissions/7b82e6cc-f819-44bc-a684-a1d60ea68d2e

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D mu lam : Int) :
    (D - mu) * lam * lam + D * D * lam + D * D * mu
      = (lam + D) * ((D - mu) * lam + D * mu) := by
  grind
