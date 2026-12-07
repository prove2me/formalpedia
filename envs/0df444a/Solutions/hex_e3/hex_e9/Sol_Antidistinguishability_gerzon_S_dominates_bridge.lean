-- Prove2me | solution 1 for Antidistinguishability.gerzon_S_dominates_bridge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:52:02.672149+00:00
-- url     : https://prove2.me/submissions/5ac0d599-2d7e-4ad8-8841-a6844b17a2ec

namespace Antidistinguishability

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (S mu : Int) (hmu : 0 ≤ mu) (hle : mu ≤ S) :
    8 * (mu * mu) + (S - mu) * (S - mu) ≤ 8 * (S * S) := by
  have id_eq : 8 * (S * S) - (8 * (mu * mu) + (S - mu) * (S - mu))
      = (S - mu) * (7 * S + 9 * mu) := by
    rw [int_sq_sub S mu, Int.sub_mul, Int.mul_add, Int.mul_add]
    have c1 : S * (9 * mu) = 9 * (S * mu) := by ac_rfl
    have c2 : mu * (7 * S) = 7 * (S * mu) := by ac_rfl
    have c3 : mu * (9 * mu) = 9 * (mu * mu) := by ac_rfl
    have c4 : S * (7 * S) = 7 * (S * S) := by ac_rfl
    rw [c1, c2, c3, c4]
    omega
  have d1 : 0 ≤ S - mu := by omega
  have d2 : 0 ≤ 7 * S + 9 * mu := by omega
  have hprod := Int.mul_nonneg d1 d2
  omega
