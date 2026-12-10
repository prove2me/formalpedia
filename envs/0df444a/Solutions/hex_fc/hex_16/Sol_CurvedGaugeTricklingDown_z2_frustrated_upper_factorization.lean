-- Prove2me | solution 1 for CurvedGaugeTricklingDown.z2_frustrated_upper_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:06:01.20439+00:00
-- url     : https://prove2.me/submissions/39e9976c-d173-4a02-addb-224980279e69

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D nu lam : Int) :
    (D + nu) * lam * lam + D * D * lam - D * D * nu
      = (lam + D) * ((D + nu) * lam - D * nu) := by
  grind
