-- Prove2me | solution 1 for TwinModuleCore.windmill_g2_dvd_r_beta
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:21:59.553481+00:00
-- url     : https://prove2.me/submissions/7fd8b12a-0717-4d0b-a0ec-9fbc41b045d2

theorem solution (c r m : Nat) :
    Nat.gcd (c + m) (c * (r - 1)) ∣ r * (c + m) :=
  Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left (c + m) (c * (r - 1))) r
