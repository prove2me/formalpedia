-- Prove2me | solution 1 for CrissCrossDeletion.T08_exact_L2_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:30:33.514298+00:00
-- url     : https://prove2.me/submissions/19fe25fc-b818-404e-ac40-8d03406fbc48

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (q : Nat) (hq : 2 ≤ q) :
    2 * 2 * (q - 1) * (q - 1) + 2 * q - 1 = 4 * q * q - 6 * q + 3 := by
  have hq' : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
  rcases hq' with ⟨d, rfl⟩
  have hsub : d + 2 - 1 = d + 1 := by omega
  rw [hsub]
  have h1 : 2 * 2 * (d + 1) * (d + 1) = 4 * (d * d + 2 * d + 1) := by
    rw [Nat.mul_assoc (2 * 2) (d + 1) (d + 1), Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : 4 * (d + 2) * (d + 2) = 4 * (d * d + 4 * d + 4) := by
    rw [Nat.mul_assoc 4 (d + 2) (d + 2), Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [h1, h2]
  omega
