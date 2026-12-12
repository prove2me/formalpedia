-- Prove2me | solution 1 for StrongBMVStabilitySharp.phase_monotonicity_coeffs_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:45:37.279066+00:00
-- url     : https://prove2.me/submissions/564db574-7838-4c34-a3d8-9a7ccc9f883f

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m r : Nat) (hr : r < m) :
    (r + 1) * (m - r) >= 1 := by
  have h1 : r + 1 >= 1 := by omega
  have h2 : m - r >= 1 := by omega
  exact Nat.mul_le_mul h1 h2
