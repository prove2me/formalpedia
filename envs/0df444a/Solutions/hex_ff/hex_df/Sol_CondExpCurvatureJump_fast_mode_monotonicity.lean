-- Prove2me | solution 1 for CondExpCurvatureJump.fast_mode_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:28:52.317233+00:00
-- url     : https://prove2.me/submissions/e32e19c7-0803-4e57-bcd5-4eade4648d20

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (R g1Y g2Y g1Z g2Z : Int)
    (hR : 0 ≤ R) (hg1Z : 0 ≤ g1Z)
    (hY : 2 * (1 + R) * g2Y = (1 - R) * g1Y)
    (hZ : g1Z ≤ 2 * g2Z) :
    (1 - R) * (g1Y + g1Z) ≤ 2 * (1 + R) * (g2Y + g2Z) := by
  have hdiff : 0 ≤ (1 + R) * (2 * g2Z - g1Z) + 2 * R * g1Z := by
    have h1 : 0 ≤ (1 + R) * (2 * g2Z - g1Z) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 2 * R * g1Z := Int.mul_nonneg (by omega) hg1Z
    omega
  have hident :
      2 * (1 + R) * (g2Y + g2Z) - (1 - R) * (g1Y + g1Z) =
        (1 + R) * (2 * g2Z - g1Z) + 2 * R * g1Z := by
    grind
  omega
