-- Prove2me | solution 1 for YMAdjointStringBreaking.g0_cancellation_sun
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:29:43.194204+00:00
-- url     : https://prove2.me/submissions/11c945fc-c61f-4118-9462-16f1072f2e4e

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (N : Nat) : (2 * N) * (N * N - 1) = (N * N - 1) * (2 * N) := by
  exact Nat.mul_comm (2 * N) (N * N - 1)
