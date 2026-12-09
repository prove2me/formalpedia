-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.q_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:44:52.906475+00:00
-- url     : https://prove2.me/submissions/2880e48e-90a6-416c-ba86-91b80af40ada

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.q < P.k := by
  unfold q k
  have hp := P.pow2_ge_two
  have hq : 1 ≤ P.u + P.v + 1 := by omega
  have h1 : 1 * (P.u + P.v + 1) < P.pow2 * (P.u + P.v + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hq
  rw [Nat.one_mul] at h1
  exact h1
