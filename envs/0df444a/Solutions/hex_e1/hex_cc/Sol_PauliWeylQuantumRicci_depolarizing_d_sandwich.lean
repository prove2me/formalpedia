-- Prove2me | solution 1 for PauliWeylQuantumRicci.depolarizing_d_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:13:33.748004+00:00
-- url     : https://prove2.me/submissions/ca02a55a-8c6d-41e9-84f7-8dece58c8139

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (d : Nat) (hd : d ≥ 2) :
    (d * d + 2) * (d + 1) < (d * d) * (d + 3) := by
  have h1 : d * d > d + 1 := by
    have h2 : d * d ≥ 2 * d := Nat.mul_le_mul_right d hd
    omega
  -- (d^2 + 2)(d + 1) = d^3 + d^2 + 2d + 2;  d^2(d + 3) = d^3 + 3 d^2
  -- Difference = 2 d^2 - 2 d - 2 = 2(d^2 - d - 1) > 0
  have h_lhs : (d * d + 2) * (d + 1) = d * d * d + d * d + 2 * d + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h_rhs : d * d * (d + 3) = d * d * d + 3 * (d * d) := by
    rw [Nat.mul_add]
    omega
  omega
