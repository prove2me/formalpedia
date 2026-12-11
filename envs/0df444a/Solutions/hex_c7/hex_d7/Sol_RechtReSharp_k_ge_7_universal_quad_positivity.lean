-- Prove2me | solution 1 for RechtReSharp.k_ge_7_universal_quad_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:44:43.30986+00:00
-- url     : https://prove2.me/submissions/d09284c2-e32e-4053-a8db-2bbd1de46765

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Int) (hk : 7 <= k) :
    (0 : Int) < 15000000 * k * (k - 1)
      - 18900000 * k * (k - 1)
      + 3969 * (588 * k - 2000) * (3 * k - 1) := by
  have h1 : 15000000 * k * (k - 1) - 18900000 * k * (k - 1)
      + 3969 * (588 * k - 2000) * (3 * k - 1)
      = 3101316 * ((k - 7) * (k - 7)) + 21170652 * (k - 7) + 4168080 := by
    grind
  have hu : 0 <= k - 7 := by omega
  have hsq : 0 <= (k - 7) * (k - 7) := Int.mul_nonneg hu hu
  omega
