-- Prove2me | solution 1 for ConjectureCSharpExt.mod24_exponent_two_all_divisors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:28:43.660523+00:00
-- url     : https://prove2.me/submissions/757dcf4e-4b9a-4e9f-b65a-237b8c671863

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution :
    (∀ k : Nat, 8 * ((k * (k + 1)) / 2) + 1 = (2 * k + 1) * (2 * k + 1)) ∧
    (∀ k : Nat, 3 * (3 * k * k + 2 * k) + 1 = (3 * k + 1) * (3 * k + 1) ∧
                3 * (3 * k * k + 4 * k + 1) + 1 = (3 * k + 2) * (3 * k + 2)) ∧
    (∀ k : Nat, 24 * ((3 * k * k + k) / 2) + 1 = (6 * k + 1) * (6 * k + 1) ∧
                24 * ((3 * k * k + 5 * k + 2) / 2) + 1 = (6 * k + 5) * (6 * k + 5)) := by
  have h2even : ∀ a b : Nat, (a % 2 = 0 ∨ b % 2 = 0) → 2 * ((a * b) / 2) = a * b := by
    intro a b hab
    cases hab with
    | inl ha =>
      have h1 : a = 2 * (a / 2) := by omega
      have h2 : a * b = 2 * ((a / 2) * b) := by
        calc a * b = (2 * (a / 2)) * b := by rw [← h1]
          _ = 2 * ((a / 2) * b) := Nat.mul_assoc 2 (a / 2) b
      omega
    | inr hb =>
      have h1 : b = 2 * (b / 2) := by omega
      have h2 : a * b = 2 * (a * (b / 2)) := by
        calc a * b = a * (2 * (b / 2)) := by rw [← h1]
          _ = (a * 2) * (b / 2) := (Nat.mul_assoc a 2 (b / 2)).symm
          _ = (2 * a) * (b / 2) := by rw [Nat.mul_comm a 2]
          _ = 2 * (a * (b / 2)) := Nat.mul_assoc 2 a (b / 2)
      omega
  have h2div : ∀ k : Nat, 2 * ((k * (k + 1)) / 2) = k * (k + 1) := fun k =>
    h2even k (k + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h4 : 8 * ((k * (k + 1)) / 2) = 4 * (k * (k + 1)) := by
      have h8 : (8 : Nat) = 4 * 2 := rfl
      rw [h8, Nat.mul_assoc, h2div k]
    rw [h4, Nat.mul_add, Nat.mul_one]
    have h1 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h22 : 2 * k * (2 * k) = 4 * (k * k) := by
        calc 2 * k * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
          _ = 2 * (2 * (k * k)) := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
          _ = (2 * 2) * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
          _ = 4 * (k * k) := rfl
      omega
    rw [h1, Nat.mul_add]
  · intro k
    have h33 : 3 * k * (3 * k) = 3 * (3 * k * k) := by
      calc 3 * k * (3 * k) = 3 * (k * (3 * k)) := Nat.mul_assoc 3 k (3 * k)
        _ = 3 * (3 * k * k) := by rw [← Nat.mul_assoc k 3 k, Nat.mul_comm k 3]
    constructor
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← h33]; omega
    · rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, ← h33]; omega
  · intro k
    have h66 : 6 * k * (6 * k) = 36 * (k * k) := by
      calc 6 * k * (6 * k) = 6 * (k * (6 * k)) := Nat.mul_assoc 6 k (6 * k)
        _ = 6 * (6 * (k * k)) := by rw [← Nat.mul_assoc k 6 k, Nat.mul_comm k 6, Nat.mul_assoc]
        _ = (6 * 6) * (k * k) := (Nat.mul_assoc 6 6 (k * k)).symm
        _ = 36 * (k * k) := rfl
    have hfac1 : 3 * k * k + k = k * (3 * k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc]
    have hev1 : 2 * ((3 * k * k + k) / 2) = 3 * k * k + k := by
      rw [hfac1]; exact h2even k (3 * k + 1) (by omega)
    have hfac2 : 3 * k * k + 5 * k + 2 = (k + 1) * (3 * k + 2) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have h3k : k * (3 * k) = 3 * k * k := by
        rw [← Nat.mul_assoc, Nat.mul_comm k 3]
      omega
    have hev2 : 2 * ((3 * k * k + 5 * k + 2) / 2) = 3 * k * k + 5 * k + 2 := by
      rw [hfac2]; exact h2even (k + 1) (3 * k + 2) (by omega)
    have h24eq : (24 : Nat) = 12 * 2 := rfl
    constructor
    · rw [h24eq, Nat.mul_assoc, hev1]
      have h12m : 12 * (3 * k * k + k) = 36 * (k * k) + 12 * k := by
        rw [Nat.mul_add, Nat.mul_assoc 3 k k, ← Nat.mul_assoc 12 3 (k * k)]
      have hr : (6 * k + 1) * (6 * k + 1) = 36 * (k * k) + 12 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, h66]; omega
      rw [h12m, hr]
    · rw [h24eq, Nat.mul_assoc, hev2]
      have h12m : 12 * (3 * k * k + 5 * k + 2) = 36 * (k * k) + 60 * k + 24 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 3 k k, ← Nat.mul_assoc 12 3 (k * k),
            ← Nat.mul_assoc 12 5 k]
      have hr : (6 * k + 5) * (6 * k + 5) = 36 * (k * k) + 60 * k + 25 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h66]
        have h65 : 6 * k * 5 = 30 * k := by rw [Nat.mul_comm (6 * k) 5, ← Nat.mul_assoc 5 6 k]
        have h56 : 5 * (6 * k) = 30 * k := by rw [← Nat.mul_assoc 5 6 k]
        rw [h65, h56]; omega
      rw [h12m, hr]
