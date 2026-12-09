-- Prove2me | solution 1 for GromovDistanceSNFCore.uniform_block_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:07:26.314251+00:00
-- url     : https://prove2.me/submissions/d0f00ae3-375a-494f-8406-4217a532cf07

theorem solution (r b : Nat) :
    r ∣ b * (r - 1) * r :=
  Nat.dvd_mul_left r (b * (r - 1))
