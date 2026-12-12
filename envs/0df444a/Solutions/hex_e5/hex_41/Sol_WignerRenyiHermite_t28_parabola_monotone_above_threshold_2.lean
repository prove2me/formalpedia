-- Prove2me | solution 2 for WignerRenyiHermite.t28_parabola_monotone_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:31:24.203113+00:00
-- url     : https://prove2.me/submissions/b83902ff-7660-42eb-aca4-fb72c59ebdb2

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N u1 u2 den : Int)
    (hN : 1 ≤ N) (hthr : den ≤ N * u1) (hle : u1 ≤ u2) :
    (N * u1 - den) * (N * u1 - den) ≤ (N * u2 - den) * (N * u2 - den) := by
  have ha : 0 ≤ N * u1 - den := Int.sub_nonneg.mpr hthr
  have hdiff : 0 ≤ N * (u2 - u1) := Int.mul_nonneg (Int.le_trans (by decide) hN) (Int.sub_nonneg.mpr hle)
  have hle2 : N * u1 - den ≤ N * u2 - den := by
    have hmul : N * (u2 - u1) = N * u2 - N * u1 := Int.mul_sub N u2 u1
    omega
  exact Int.mul_le_mul hle2 hle2 ha (Int.le_trans ha hle2)
