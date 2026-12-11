-- Prove2me | solution 1 for PathJoinMonoid.T10_M13_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:30:47.25216+00:00
-- url     : https://prove2.me/submissions/783230e7-2fb2-445d-a2ea-7a304d447ce6

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    M13.all (fun x => intEq x.a (-1) || intEq x.a 0 || intEq x.a 1) = true := by
  rfl
