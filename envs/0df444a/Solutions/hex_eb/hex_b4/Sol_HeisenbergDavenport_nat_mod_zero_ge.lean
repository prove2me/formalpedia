-- Prove2me | solution 1 for HeisenbergDavenport.nat_mod_zero_ge
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:40.604789+00:00
-- url     : https://prove2.me/submissions/f4c3d91a-0cf7-4a16-9c92-f89a31dd7f6f

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (a p : Nat) (hpos : 1 ≤ a) (hmod : a % p = 0) : p ≤ a := by
  exact Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
