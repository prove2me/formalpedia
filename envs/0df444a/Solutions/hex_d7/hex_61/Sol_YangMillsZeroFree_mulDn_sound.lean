-- Prove2me | solution 1 for YangMillsZeroFree.mulDn_sound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:59:09.059837+00:00
-- url     : https://prove2.me/submissions/039bf3fe-7740-417d-9324-38b2db2dbb80

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) : mulDn a b * S ≤ a * b := by
  unfold mulDn
  exact Nat.div_mul_le_self _ _
