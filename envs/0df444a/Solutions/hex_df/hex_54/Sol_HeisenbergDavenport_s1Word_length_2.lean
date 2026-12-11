-- Prove2me | solution 2 for HeisenbergDavenport.s1Word_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:08:48.321225+00:00
-- url     : https://prove2.me/submissions/1cc4736b-9e18-4dff-8989-99c4269f336b

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (s1Word k).length = 3 * (2 * k + 1) - 1 := by
  unfold s1Word
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega
