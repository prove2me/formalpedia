-- Prove2me | solution 1 for FermionicKyFanMultigraph.thm3_A1_exact_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:39:31.011598+00:00
-- url     : https://prove2.me/submissions/b7a9151d-765b-41b6-ac52-e2975ab5aeb6

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (L t S u w : Int) :
    (S - L + 2 * u) * (L + S - w) - (t + u - w) * (t + u - w)
      = (S * S - L * L - t * t)
        + u * (2 * L - 2 * t + 2 * S - u)
        + w * (L + 2 * t - S - w) := by
  grind
