-- Prove2me | solution 1 for DistanceLaplacianSNFCore.split_gcd_lcm_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:51:16.019598+00:00
-- url     : https://prove2.me/submissions/793f343a-6f9d-44bf-948f-fc3f83c755f4

theorem solution (n b : Nat) :
    Nat.gcd n (n + b) * Nat.lcm n (n + b) = n * (n + b) :=
  Nat.gcd_mul_lcm n (n + b)
