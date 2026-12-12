-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.gap3_suboptimal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:54:01.514954+00:00
-- url     : https://prove2.me/submissions/8b00cd7d-92be-4ab3-b725-c50959904012

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (S b : Nat) (hgap : 2 * b + 3 ≤ S) :
    (b * (S - b)) / 2 ≤ (S * S) / 8 - 1 := by
  have hd : S = 2 * b + (S - 2 * b) := by omega
  have hge3 : 3 ≤ S - 2 * b := by omega
  generalize S - 2 * b = d at hd hge3 ⊢
  subst hd
  have hsub : 2 * b + d - b = b + d := by omega
  rw [hsub]
  have hid : 4 * (b * (b + d)) + d * d = (2 * b + d) * (2 * b + d) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm d (2 * b)]
    have h1 : 2 * b * (2 * b) = 4 * (b * b) := by
      rw [Nat.mul_assoc 2 b (2 * b), ← Nat.mul_assoc b 2 b, Nat.mul_comm b 2,
          Nat.mul_assoc 2 b b, ← Nat.mul_assoc 2 2 (b * b)]
    have h2 : 2 * b * d = 2 * (b * d) := Nat.mul_assoc 2 b d
    rw [h1, h2]
    omega
  have hd9 : 9 ≤ d * d := Nat.mul_le_mul hge3 hge3
  omega
