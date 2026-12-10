-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.strong_coupling_inverse_sigma_vs_sqrt_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:56:24.033485+00:00
-- url     : https://prove2.me/submissions/40ea68a7-c68f-4f0e-a03d-c0c94c87b41e

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution (s : Nat) (hs : 2 ≤ s) :
    2 * s ≤ s * s := by
  exact Nat.mul_le_mul_right s hs
