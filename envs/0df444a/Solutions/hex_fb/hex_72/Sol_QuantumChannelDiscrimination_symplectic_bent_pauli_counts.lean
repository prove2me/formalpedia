-- Prove2me | solution 1 for QuantumChannelDiscrimination.symplectic_bent_pauli_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:10:42.132236+00:00
-- url     : https://prove2.me/submissions/e9f5cf5e-e360-4688-bce3-b0fc3a2d8c1f

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d : Nat) :
    d * (d + 1) + d * (d - 1) = 2 * (d * d) ∧
    (1 ≤ d → d * (d + 1) - d * (d - 1) = 2 * d) := by
  cases d with
  | zero => simp
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have h1 : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1) + (k + 1) := Nat.mul_succ (k + 1) (k + 1)
    have h2 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
    refine ⟨by omega, fun _ => by rw [h1, h2]; omega⟩
