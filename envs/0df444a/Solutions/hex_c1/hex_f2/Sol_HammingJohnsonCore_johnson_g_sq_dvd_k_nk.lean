-- Prove2me | solution 1 for HammingJohnsonCore.johnson_g_sq_dvd_k_nk
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:31:02.019016+00:00
-- url     : https://prove2.me/submissions/fe84ee84-6f33-4e2a-be89-8a6bcc435d3c

import Theorems.hex_63.hex_c7.Thm_HammingJohnsonCore_johnson_gcd_dvd_k
import Theorems.hex_e1.hex_b7.Thm_HammingJohnsonCore_johnson_gcd_dvd_n_minus_k

open HammingJohnsonCore

theorem solution (n k : Nat) (hk : k ≤ n) :
    (Nat.gcd n k * Nat.gcd n k) ∣ (k * (n - k)) :=
  Nat.mul_dvd_mul (johnson_gcd_dvd_k n k) (johnson_gcd_dvd_n_minus_k n k hk)
