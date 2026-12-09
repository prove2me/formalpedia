-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.universal_corrected_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:02:57.579695+00:00
-- url     : https://prove2.me/submissions/64ec0ce7-7fb8-4ff3-ab06-72e8b39c6a28

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (D r : Nat) (h : D ≤ 6 * r) :
    3 * D * r * (r + 1) ≤ 18 * r * (r + 1) * (r + 2) := by
  have h3 : 3 * D ≤ 18 * (r + 2) := by omega
  calc 3 * D * r * (r + 1)
      = (3 * D) * (r * (r + 1)) := Nat.mul_assoc _ _ _
    _ ≤ (18 * (r + 2)) * (r * (r + 1)) := Nat.mul_le_mul_right _ h3
    _ = 18 * ((r * (r + 1)) * (r + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (r + 2) (r * (r + 1))]
    _ = 18 * r * (r + 1) * (r + 2) := by simp only [Nat.mul_assoc]
