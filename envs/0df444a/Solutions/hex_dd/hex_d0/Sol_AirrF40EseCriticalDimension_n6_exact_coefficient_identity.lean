-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n6_exact_coefficient_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:47:48.670984+00:00
-- url     : https://prove2.me/submissions/edeb33ad-0d3c-4e3a-97da-c8e1669cfc95

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (nu2 nu3 : Nat) (h2 : nu2 ≥ 3) (hlt : nu2 < nu3) :
    nu2 * nu3 * (nu3 * nu3 - nu2 * nu2) + nu2 * (nu2 * nu2 - 1) * nu3 =
    nu3 * (nu3 * nu3 - 1) * nu2 := by
  have hsq2 : nu2 * nu2 ≥ 1 := by
    have : nu2 * nu2 ≥ 9 := Nat.mul_le_mul h2 h2
    omega
  have hsq3 : nu3 * nu3 > nu2 * nu2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  have hsum : (nu3 * nu3 - nu2 * nu2) + (nu2 * nu2 - 1) = nu3 * nu3 - 1 := by omega
  have hcomm1 : nu2 * (nu2 * nu2 - 1) * nu3 = nu2 * nu3 * (nu2 * nu2 - 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (nu2 * nu2 - 1) nu3, ← Nat.mul_assoc]
  have hcomm2 : nu3 * (nu3 * nu3 - 1) * nu2 = nu2 * nu3 * (nu3 * nu3 - 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (nu3 * nu3 - 1) nu2, ← Nat.mul_assoc, Nat.mul_comm nu3 nu2]
  rw [hcomm1, hcomm2, ← Nat.mul_add, hsum]
