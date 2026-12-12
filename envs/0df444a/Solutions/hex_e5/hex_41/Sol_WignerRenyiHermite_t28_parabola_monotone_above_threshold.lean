-- Prove2me | solution 1 for WignerRenyiHermite.t28_parabola_monotone_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:23:19.562324+00:00
-- url     : https://prove2.me/submissions/344ce14a-239f-4e9f-a0de-fd456c8d2cd1

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N u1 u2 den : Int)
    (hN : 1 ≤ N) (hthr : den ≤ N * u1) (hle : u1 ≤ u2) :
    (N * u1 - den) * (N * u1 - den) ≤ (N * u2 - den) * (N * u2 - den) := by
  have h1 : N * u1 ≤ N * u2 := Int.mul_le_mul_of_nonneg_left hle (by omega)
  have h0 : 0 ≤ N * u1 - den := by omega
  have h2 : N * u1 - den ≤ N * u2 - den := by omega
  exact Int.mul_le_mul h2 h2 h0 (by omega)
