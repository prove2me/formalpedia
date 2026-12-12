-- Prove2me | solution 1 for WelshChromaticSharp.nat_four_prod_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:07:39.822969+00:00
-- url     : https://prove2.me/submissions/650a51e4-774e-403a-a805-523057616565

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_ba.hex_8d.Thm_WelshChromaticSharp_k3_nat_add_sq

open WelshChromaticSharp

theorem solution (x y : Nat) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  rw [k3_nat_add_sq]
  have hsq : 2 * (x * y) ≤ x * x + y * y := by
    cases Nat.le_total x y with
    | inl h =>
      let t : Nat := y - x
      have hy : y = x + t := by omega
      rw [hy]; simp only [Nat.mul_add, Nat.add_mul]
      have hc : t * x = x * t := Nat.mul_comm t x
      rw [hc]; omega
    | inr h =>
      let t : Nat := x - y
      have hx : x = y + t := by omega
      rw [hx]; simp only [Nat.mul_add, Nat.add_mul]
      have hc : t * y = y * t := Nat.mul_comm t y
      rw [hc]; omega
  omega
