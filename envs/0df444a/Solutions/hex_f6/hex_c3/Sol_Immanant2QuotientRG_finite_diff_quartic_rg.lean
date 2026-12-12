-- Prove2me | solution 1 for Immanant2QuotientRG.finite_diff_quartic_rg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:14:42.993593+00:00
-- url     : https://prove2.me/submissions/d251921f-e1b9-4f4e-8d32-26bdc9629c2d

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (A B C D E : Int) :
    let f : Int → Int := fun k => A * (k * k * k * k) + B * (k * k * k) + C * (k * k) + D * k + E
    f 0 - 4 * f 1 + 6 * f 2 - 4 * f 3 + f 4 = 24 * A := by
  dsimp only
  simp only [Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add]
  omega
