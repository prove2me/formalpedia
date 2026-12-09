-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.a_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:43:50.679752+00:00
-- url     : https://prove2.me/submissions/59f3ca45-4f47-48ab-814e-7406ace1f6c2

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a < P.b := by
  unfold a b
  have hp := P.pow2_ge_two
  have h1 : 2 * P.u + 1 < 2 * P.v + 1 := by have := P.huv; omega
  exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
