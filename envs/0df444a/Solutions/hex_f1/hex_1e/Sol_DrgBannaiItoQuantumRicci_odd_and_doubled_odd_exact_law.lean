-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.odd_and_doubled_odd_exact_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:34:30.838968+00:00
-- url     : https://prove2.me/submissions/05c67835-17de-4221-968e-8b6223259c51

import Mathlib

theorem solution (k v : Int) (hk : k ≥ 3) (hv : v ≥ 10) :
    (4 - 2 * k ≤ -2) ∧
    ((4 - 2 * k) * v < 4) ∧
    (4 - 2 * k < 2 * k) := by
  refine ⟨by omega, ?_, by omega⟩
  nlinarith
