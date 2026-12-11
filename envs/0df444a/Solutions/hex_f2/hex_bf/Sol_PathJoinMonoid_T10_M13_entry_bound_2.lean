-- Prove2me | solution 2 for PathJoinMonoid.T10_M13_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:30:54.143428+00:00
-- url     : https://prove2.me/submissions/0e58b140-07a6-4b99-a669-0a8946f36ef5

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution :
    M13.all (fun x => intEq x.a (-1) || intEq x.a 0 || intEq x.a 1) = true := by
  decide
