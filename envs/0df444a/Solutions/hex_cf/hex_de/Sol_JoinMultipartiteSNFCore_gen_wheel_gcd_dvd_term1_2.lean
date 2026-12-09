-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:17:19.089259+00:00
-- url     : https://prove2.me/submissions/73879537-913c-4aa7-beae-5a8aae6a16fe

theorem solution (a s : Nat) :
    Nat.gcd s (a - 1) ∣ (a - 2) * s := by
  exact Nat.dvd_trans (Nat.gcd_dvd_left s (a - 1)) (Nat.dvd_mul_left s (a - 2))
