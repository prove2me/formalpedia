-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.open_ladder_euler_betti_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:09:09.794709+00:00
-- url     : https://prove2.me/submissions/871bd81e-b2d2-42b6-aa69-2f141f6549f7

import Mathlib
theorem solution (Lx : Nat) (hLx : 1 ≤ Lx) :
    let V := 2 * (Lx + 1)
    let E := 3 * Lx + 1
    let P := Lx
    E - (V - 1) = P ∧ V - 1 ≤ E := by
  intro V E P
  constructor <;> simp only [V, E, P] <;> omega
