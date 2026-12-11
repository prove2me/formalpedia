-- Prove2me | solution 2 for QuantumEpidemiology.T31_rabi_discriminant_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:28:31.064784+00:00
-- url     : https://prove2.me/submissions/77ea5c4c-2d61-445f-be0b-3659ecdd523a

import Theorems.hex_36.hex_a6.Thm_QuantumEpidemiology_mul_const_prod

open QuantumEpidemiology

theorem solution (c2 w2 : Int) :
    1024 * (w2 * w2) - 832 * (c2 * w2) + 512 * (c2 * c2) =
      (32 * w2 - 13 * c2) * (32 * w2 - 13 * c2) + 343 * (c2 * c2) := by
  have e : (32 * w2 - 13 * c2) * (32 * w2 - 13 * c2) =
      1024 * (w2 * w2) - 832 * (c2 * w2) + 169 * (c2 * c2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (32 * w2) * (32 * w2) = 1024 * (w2 * w2) := mul_const_prod 32 32 w2 w2
    have h2 : (32 * w2) * (13 * c2) = 416 * (c2 * w2) := by
      rw [mul_const_prod 32 13 w2 c2, Int.mul_comm w2 c2]
      rfl
    have h3 : (13 * c2) * (32 * w2) = 416 * (c2 * w2) := mul_const_prod 13 32 c2 w2
    have h4 : (13 * c2) * (13 * c2) = 169 * (c2 * c2) := mul_const_prod 13 13 c2 c2
    rw [h1, h2, h3, h4]
    omega
  rw [e]
  omega
