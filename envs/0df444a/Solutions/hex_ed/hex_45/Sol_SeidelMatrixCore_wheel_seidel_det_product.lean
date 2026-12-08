-- Prove2me | solution 1 for SeidelMatrixCore.wheel_seidel_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:15:08.731978+00:00
-- url     : https://prove2.me/submissions/e51f7512-0cd5-4391-b598-c25ece9a7777

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (n y c : Nat) :
    Nat.gcd n y * ((c * n * y) / Nat.gcd n y) = c * n * y := by
  have hd : Nat.gcd n y ∣ c * n * y :=
    Nat.dvd_trans (Nat.gcd_dvd_left n y)
      (Nat.dvd_trans (Nat.dvd_mul_left n c) (Nat.dvd_mul_right (c * n) y))
  exact Nat.mul_div_cancel' hd
