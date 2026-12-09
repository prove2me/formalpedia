-- Prove2me | solution 1 for FrontierF133.mobius_odd_dist_top_ge2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:29:47.980599+00:00
-- url     : https://prove2.me/submissions/8cdf252e-5ddc-4b77-a93e-28883d3ed92e

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (n : Nat) (hn : 1 ≤ n) :
    2 ≤ (n + 1) * (n + 1) - 2 := by
  have h1 : 2 * 2 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega
