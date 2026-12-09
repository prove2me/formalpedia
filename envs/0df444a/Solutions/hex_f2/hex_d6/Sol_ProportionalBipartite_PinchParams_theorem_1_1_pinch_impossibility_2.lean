-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.theorem_1_1_pinch_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:46:17.508196+00:00
-- url     : https://prove2.me/submissions/ac4f05f6-9a90-4d8f-b6a1-42e422d9fc49

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_92.hex_ba.Thm_ProportionalBipartite_PinchParams_pinch_boundary
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) (j : Nat) (hj : j ≤ P.q) :
    2 * (P.q - j) + P.p ≠ P.b := by
  have hbnd := P.pinch_boundary
  have hbpos : 1 ≤ P.b := by
    unfold b
    have hp := P.pow2_ge_two
    have : 2 * 1 ≤ P.pow2 * (2 * P.v + 1) := Nat.mul_le_mul hp (by omega)
    omega
  have hj0 : P.j0 ≤ P.q := by unfold j0 q; omega
  by_cases hlt : j < P.j0
  · have hge : P.q - j ≥ P.q - P.j0 + 1 := by omega
    omega
  · have hle : P.q - j ≤ P.q - P.j0 := by omega
    omega
