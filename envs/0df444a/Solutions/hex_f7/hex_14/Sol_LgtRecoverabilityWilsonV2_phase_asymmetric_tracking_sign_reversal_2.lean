-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.phase_asymmetric_tracking_sign_reversal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:00:49.576486+00:00
-- url     : https://prove2.me/submissions/14a7e010-1ac2-42b8-9d34-dc4541e9439d

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution
    (f : Nat → Nat) (sig1 sig2 : Nat)
    (hAnti : ∀ a b, a ≤ b → f b ≤ f a)
    (hSig : sig1 ≤ sig2) (hXi : f sig1 < f sig2) : False := by
  have hle := hAnti sig1 sig2 hSig
  omega
