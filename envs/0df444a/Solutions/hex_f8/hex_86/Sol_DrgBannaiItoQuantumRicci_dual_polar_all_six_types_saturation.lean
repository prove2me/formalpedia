-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.dual_polar_all_six_types_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:05:59.893872+00:00
-- url     : https://prove2.me/submissions/b61acc11-bd08-452c-9827-00a93dd21ae5

import Mathlib

theorem solution (q Qe k : Int) (hq : q ≥ 2) (hQe : Qe ≥ 1) (hk : k ≥ 2) :
    let a1 := Qe - 1
    let c2 := q + 1
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c (Qe - 1) = (a1 + 4) * c2 + 2 * k * (q - 1) ∧
    f4c (-1)     = f4c (Qe - 1) + 4 * Qe ∧
    f4c (Qe - 1) > (a1 + 4) * c2 ∧
    f4c (-1)     > (a1 + 4) * c2 := by
  intro a1 c2 f4c
  simp only [f4c, a1, c2]
  refine ⟨by ring, by ring, by nlinarith, by nlinarith⟩
