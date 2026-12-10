-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_fq_algebra_super_totient_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:14:13.017006+00:00
-- url     : https://prove2.me/submissions/4152859f-d878-4847-8d36-806e286a59c5

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (q U N0 N1 : Nat)
    (hq : 2 ≤ q) (hN1le : N1 ≤ U) (hN1pos : 1 ≤ N1)
    (hbal : (q - 1) * N1 = U - N0) :
    (U - N0) + U + (q - 2) * (U - N1) = U * (q - 1) + N1 ∧
    U * (q - 1) < U * (q - 1) + N1 := by
  constructor
  · have hq2 : q - 1 = (q - 2) + 1 := by omega
    have hsplit : (q - 2) * N1 + N1 = U - N0 := by
      have h1 : (q - 2) * N1 + N1 = ((q - 2) + 1) * N1 := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, ← hq2, hbal]
    have hmul_sub : (q - 2) * (U - N1) + (q - 2) * N1 = (q - 2) * U := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hN1le]
    have hU : U * (q - 1) = (q - 2) * U + U := by
      rw [hq2, Nat.mul_add, Nat.mul_one, Nat.mul_comm U (q - 2)]
    omega
  · omega
