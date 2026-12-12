-- Prove2me | solution 1 for QuantumMarginalMonogamy.shadow_dual_n9_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:07:51.892686+00:00
-- url     : https://prove2.me/submissions/5bc32aca-7167-4420-ab1a-44b67b438b0e

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (A1 A2 A3 A4 : Int)
    (hS8 : 0 ≤ 18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
    (hW2 : 0 ≤ 36 - 16 * A1 + 4 * A2)
    (hW3 : 0 ≤ -84 + 56 * A1 - 28 * A2 + 8 * A3)
    (hT3 : 0 ≤ 8 * A3 - 84) :
    9 ≤ A4 := by
  have hid :
      56 * (A4 - 9)
        = 28 * (18 - 14 * A1 + 10 * A2 - 6 * A3 + 2 * A4)
        + 21 * (36 - 16 * A1 + 4 * A2)
        + 13 * (-84 + 56 * A1 - 28 * A2 + 8 * A3)
        + 8 * (8 * A3 - 84) := by
    grind
  omega
