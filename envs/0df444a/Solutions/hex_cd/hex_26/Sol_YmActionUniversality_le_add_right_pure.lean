-- Prove2me | solution 1 for YmActionUniversality.le_add_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:22.049193+00:00
-- url     : https://prove2.me/submissions/0cbdf6a4-ac3f-44d7-908e-4edaedd8444a

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (a b : Nat) : a ≤ a + b := by
  omega
