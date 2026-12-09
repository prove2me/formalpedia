-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.q_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:42:30.796858+00:00
-- url     : https://prove2.me/submissions/4eec270f-f5bc-40d1-833d-e7235cc5b1f5

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.q < P.k := by
  unfold PinchParams.k PinchParams.q
  have h2 : 2 ≤ P.pow2 := by
    unfold PinchParams.pow2
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := P.r)
    omega
  have h := Nat.mul_le_mul_right (P.u + P.v + 1) h2
  omega
