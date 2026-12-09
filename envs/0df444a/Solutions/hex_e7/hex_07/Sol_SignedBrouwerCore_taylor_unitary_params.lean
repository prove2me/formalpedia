-- Prove2me | solution 1 for SignedBrouwerCore.taylor_unitary_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:38:47.983011+00:00
-- url     : https://prove2.me/submissions/c2c22c1e-6eea-47ef-b46c-04c5fe212c67

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution (q : Nat) :
    let r := q * q - q + 1
    let k := q * r
    let n := q * q * q + 1
    k + r = n ∧
    r * (q * q) = k * q ∧
    r * (q * q * q * q) + k * (q * q) = n * (n - 1) := by
  have hqq : q ≤ q * q := Nat.le_mul_self q
  dsimp only
  have hr : q * q - q + 1 + q = q * q + 1 := by omega
  have hkr : q * (q * q - q + 1) + (q * q - q + 1) = q * q * q + 1 := by
    have hmul : q * (q * q - q + 1) + q * q = q * q * q + q := by
      calc q * (q * q - q + 1) + q * q
          = q * (q * q - q + 1 + q) := (Nat.mul_add q _ q).symm
        _ = q * (q * q + 1) := by rw [hr]
        _ = q * (q * q) + q * 1 := Nat.mul_add q (q * q) 1
        _ = q * q * q + q := by rw [Nat.mul_one, Nat.mul_assoc]
    omega
  have htr : (q * q - q + 1) * (q * q) = q * (q * q - q + 1) * q := by
    calc (q * q - q + 1) * (q * q)
        = (q * q - q + 1) * q * q := (Nat.mul_assoc _ q q).symm
      _ = q * (q * q - q + 1) * q := by rw [Nat.mul_comm (q * q - q + 1) q]
  have htr2 : (q * q - q + 1) * (q * q * q * q) +
      q * (q * q - q + 1) * (q * q) = (q * q * q + 1) * (q * q * q + 1 - 1) := by
    have hsub : q * q * q + 1 - 1 = q * q * q := by omega
    rw [hsub]
    have f1 : (q * q - q + 1) * (q * q * q * q) =
        q * (q * q - q + 1) * (q * q * q) := by
      calc (q * q - q + 1) * (q * q * q * q)
          = (q * q - q + 1) * (q * (q * q * q)) := by
            congr 1; simp only [Nat.mul_assoc]
        _ = (q * q - q + 1) * q * (q * q * q) := (Nat.mul_assoc _ q _).symm
        _ = q * (q * q - q + 1) * (q * q * q) := by rw [Nat.mul_comm (q * q - q + 1) q]
    have f2 : q * (q * q - q + 1) * (q * q) =
        (q * q - q + 1) * (q * q * q) := by
      calc q * (q * q - q + 1) * (q * q)
          = (q * q - q + 1) * q * (q * q) := by rw [Nat.mul_comm q (q * q - q + 1)]
        _ = (q * q - q + 1) * (q * q * q) := by simp only [Nat.mul_assoc]
    rw [f1, f2, ← Nat.add_mul, hkr]
  exact ⟨hkr, htr, htr2⟩
