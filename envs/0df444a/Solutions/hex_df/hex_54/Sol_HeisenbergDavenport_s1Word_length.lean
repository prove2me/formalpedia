-- Prove2me | solution 1 for HeisenbergDavenport.s1Word_length
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:34.037435+00:00
-- url     : https://prove2.me/submissions/75bd39a9-baf4-41f8-9a45-6cb303950ab6

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (hk : 1 ≤ k) :
    (s1Word k).length = 3 * (2 * k + 1) - 1 := by
  simp [s1Word]; omega
