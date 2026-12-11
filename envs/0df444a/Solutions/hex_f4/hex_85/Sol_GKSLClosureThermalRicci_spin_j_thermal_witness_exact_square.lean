-- Prove2me | solution 1 for GKSLClosureThermalRicci.spin_j_thermal_witness_exact_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:03:18.966734+00:00
-- url     : https://prove2.me/submissions/f6e9e220-cabd-41d6-9cec-7738c40744ee

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (j2 g p q t : Int) (hpq : p + q = 1) :
    let raw_times_2 :=
      2 * g * (t * t + (t - 1) * (t - 1))
      - 4 * (g - 1) * t
      - 2 * (g - 1) * j2
      + 2 * (g - 1 - (q - p))
      + 2 * g * j2
      - 4 * q * j2
    2 * g * raw_times_2
    = 2 * (2 * g * t - (2 * g - 1)) * (2 * g * t - (2 * g - 1))
      + 2 * (2 * g - 1)
      - 4 * g * (j2 + 1) * (q - p) := by
  grind
