-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.strong_coupling_inverse_sigma_vs_sqrt_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:00:38.26593+00:00
-- url     : https://prove2.me/submissions/68bda4ac-d055-40ae-9f31-a443c888a13a

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (s : Nat) (hs : 2 ≤ s) :
    2 * s ≤ s * s := by
  exact Nat.mul_le_mul_right s hs
