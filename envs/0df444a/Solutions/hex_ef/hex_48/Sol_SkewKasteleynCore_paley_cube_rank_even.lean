-- Prove2me | solution 1 for SkewKasteleynCore.paley_cube_rank_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:12:01.37865+00:00
-- url     : https://prove2.me/submissions/2eed50d4-49e8-49a3-b6cf-7469b1ece9dd

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (t : Nat) :
    ((2 * t + 2) * (2 * t + 2) * (2 * t + 2)) % 2 = 0 := by
  have h1 : (2 * t + 2) % 2 = 0 := by omega
  rw [Nat.mul_mod, h1]
  simp
