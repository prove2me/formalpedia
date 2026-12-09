-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.a_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:28.213181+00:00
-- url     : https://prove2.me/submissions/eb54e681-ef88-45dd-83b0-b9f1799522ae

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a < P.b := by
  unfold PinchParams.a PinchParams.b
  have h2 : 0 < P.pow2 := by unfold PinchParams.pow2; exact Nat.two_pow_pos _
  have := P.huv
  exact Nat.mul_lt_mul_of_pos_left (by omega) h2
