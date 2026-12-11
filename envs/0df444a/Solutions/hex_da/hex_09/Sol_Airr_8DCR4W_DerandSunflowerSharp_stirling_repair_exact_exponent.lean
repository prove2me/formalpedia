-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_exact_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:01:37.193657+00:00
-- url     : https://prove2.me/submissions/e962fc23-ac8d-45b2-865e-8d4f91325257

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (p m c1 : Nat)
    (hcm : c1 ≤ m) (hk : m - c1 ≥ 1) (hsum : c1 + 2 * (m - c1) ≤ p) :
    m + ((p - c1) - (m - c1) - 1) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 - 1 ∧
    m + ((p - c1) - (m - c1)) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 ∧
    3 * p - m - c1 + 1 ≤ 3 * p ∧
    3 * p ≤ 4 * p :=
  ⟨by omega, by omega, by omega, by omega⟩
