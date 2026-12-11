-- Prove2me | solution 1 for QuantumEpidemiology.T31_rabi_discriminant_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:39.469931+00:00
-- url     : https://prove2.me/submissions/fe36dcbc-cedb-4fb9-8b25-e5a0ba6e4bf8

import Mathlib.Tactic

theorem solution (c2 w2 : Int) :
    1024 * (w2 * w2) - 832 * (c2 * w2) + 512 * (c2 * c2) =
      (32 * w2 - 13 * c2) * (32 * w2 - 13 * c2) + 343 * (c2 * c2) := by ring
