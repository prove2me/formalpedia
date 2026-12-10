-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.collar_chain_stays_below_plob_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:13:06.458249+00:00
-- url     : https://prove2.me/submissions/57ff205c-dcad-446f-adbc-9954ccd5d723

theorem solution (num den : Int)
    (hnum : 0 < num) (hden : 0 < den) (h1 : 2 * num <= den) :
    2 * (num * num) <= den * den := by
  have h2 : num <= den := by omega
  have m1 : (2 * num) * num <= den * num := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : den * num <= den * den := Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have hL : (2 * num) * num = 2 * (num * num) := by ac_rfl
  omega
