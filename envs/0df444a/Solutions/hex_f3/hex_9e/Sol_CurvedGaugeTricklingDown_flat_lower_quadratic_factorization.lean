-- Prove2me | solution 1 for CurvedGaugeTricklingDown.flat_lower_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:06:34.525536+00:00
-- url     : https://prove2.me/submissions/12e6c9f4-c6e9-4f11-86a0-93f9ef61157e

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (D nu lam : Int) :
    -(nu + D) * lam * lam + D * D * lam + D * D * nu
      = (D - lam) * ((nu + D) * lam + D * nu) := by
  grind
