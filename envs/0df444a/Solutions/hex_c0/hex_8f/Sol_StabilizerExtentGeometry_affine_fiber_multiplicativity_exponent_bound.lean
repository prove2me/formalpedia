-- Prove2me | solution 1 for StabilizerExtentGeometry.affine_fiber_multiplicativity_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:04:43.485897+00:00
-- url     : https://prove2.me/submissions/84f35245-eaa0-416a-ac34-b9e8e9e49eb2

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution
    (d m k0 k : Nat) (hd : 1 ≤ d) (hrn : (m - 1) + k0 ≤ k) :
    d ^ (m - 1) * d ^ k0 ≤ d ^ k := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right hd hrn
