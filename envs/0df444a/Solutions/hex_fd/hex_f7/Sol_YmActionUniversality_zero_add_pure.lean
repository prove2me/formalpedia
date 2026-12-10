-- Prove2me | solution 1 for YmActionUniversality.zero_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:25.429462+00:00
-- url     : https://prove2.me/submissions/24715266-6603-427f-a17e-4735b25d0fc4

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (n : Nat) : 0 + n = n := by
  omega
