-- Prove2me | solution 2 for QuditBH.mod_add_cancel_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:00:24.490749+00:00
-- url     : https://prove2.me/submissions/dd87d98e-de03-41d1-a8d0-d0e65cd52c6c

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K u v1 v2 : Nat)
    (hv1 : v1 < K) (hv2 : v2 < K)
    (h : (u + v1) % K = (u + v2) % K) : v1 = v2 := by
  have hd1 := Nat.div_add_mod (u + v1) K
  have hd2 := Nat.div_add_mod (u + v2) K
  have hdiff : K * ((u + v1) / K) + v2 = K * ((u + v2) / K) + v1 := by omega
  by_cases hlt : (u + v1) / K < (u + v2) / K
  · have hstep : K * ((u + v1) / K + 1) <= K * ((u + v2) / K) :=
      Nat.mul_le_mul_left K hlt
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  · by_cases hgt : (u + v2) / K < (u + v1) / K
    · have hstep : K * ((u + v2) / K + 1) <= K * ((u + v1) / K) :=
        Nat.mul_le_mul_left K hgt
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
    · have heq : (u + v1) / K = (u + v2) / K := by omega
      rw [heq] at hdiff
      omega
