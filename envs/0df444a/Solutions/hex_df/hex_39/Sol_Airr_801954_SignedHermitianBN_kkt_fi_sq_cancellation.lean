-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.kkt_fi_sq_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:09:18.614239+00:00
-- url     : https://prove2.me/submissions/8ee7100a-e517-4d6b-85bb-6e4d23b1f5ca

import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (Phi f : Int) :
    f * (Phi - f) + (Phi - f) ^ 2 = Phi * (Phi - f) := by
  rw [int_pow2_eq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm f Phi]
  omega
