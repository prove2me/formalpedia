-- Prove2me | solution 1 for NazarovShcheglovaSharp.T37_n3_quartic_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:27:09.352389+00:00
-- url     : https://prove2.me/submissions/474494e6-28a5-4fac-943c-04c28afaccd0

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (x D : Int) (hx : 0 ≤ x) (h3x : 3 * x ≤ D) :
    60 * ((x * x) * (x * x)) ≤ 2 * ((D * D) * (D * D)) := by
  have h1 : 9 * (x * x) ≤ D * D := by
    have a := Int.mul_le_mul h3x h3x (by omega) (by omega)
    have b : 3 * x * (3 * x) = 9 * (x * x) := by
      have : 3 * x * (3 * x) = (3 * 3) * (x * x) := by ac_rfl
      rw [this]; rfl
    omega
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hD2 : 0 ≤ D * D := Int.mul_nonneg (by omega) (by omega)
  have h2 : 81 * ((x * x) * (x * x)) ≤ (D * D) * (D * D) := by
    have a := Int.mul_le_mul h1 h1 (by omega) hD2
    have b : 9 * (x * x) * (9 * (x * x)) = 81 * ((x * x) * (x * x)) := by
      have : 9 * (x * x) * (9 * (x * x)) = (9 * 9) * ((x * x) * (x * x)) := by ac_rfl
      rw [this]; rfl
    omega
  have hx4 : 0 ≤ (x * x) * (x * x) := Int.mul_nonneg hx2 hx2
  omega
