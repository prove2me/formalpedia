-- Prove2me | solution 2 for StabilizerExtentGeometry.affine_fiber_multiplicativity_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:06:36.247546+00:00
-- url     : https://prove2.me/submissions/faaf2e96-30d2-4ce4-8bee-75850fde828b

import Mathlib.Tactic

theorem solution
    (d m k0 k : Nat) (hd : 1 ≤ d) (hrn : (m - 1) + k0 ≤ k) :
    d ^ (m - 1) * d ^ k0 ≤ d ^ k := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right hd hrn
