-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:28.314305+00:00
-- url     : https://prove2.me/submissions/434619b9-da60-497c-9eeb-edc900cf0f65


theorem solution (a s : Nat) :
    Nat.gcd s (a - 1) ∣ (a - 2) * s := by
  exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
#print axioms solution
