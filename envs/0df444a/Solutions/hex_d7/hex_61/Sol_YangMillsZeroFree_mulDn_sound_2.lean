-- Prove2me | solution 2 for YangMillsZeroFree.mulDn_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:59:37.779781+00:00
-- url     : https://prove2.me/submissions/2e3ca56c-7129-4d82-9541-bb38f821df6e

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) : mulDn a b * S ≤ a * b := by
  unfold mulDn
  have hmod := Nat.div_add_mod (a * b) S
  rw [Nat.mul_comm]
  omega
