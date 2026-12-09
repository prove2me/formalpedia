-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_t2_quartic_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:29:34.092929+00:00
-- url     : https://prove2.me/submissions/ccaf21a9-5c27-408b-9350-fb891b1129ca

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (a : Nat) :
    243 * (a * a * a) < (a * a + 28 * a + 2968) * (a * a + 28 * a + 2968) := by
  have h1 : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
    intro x y
    by_cases h : x ≤ y
    · have hd : ∃ d, y = x + d := ⟨y - x, by omega⟩
      rcases hd with ⟨d, rfl⟩
      rw [Nat.mul_add x x d, Nat.add_mul x d (x + d), Nat.mul_add x x d, Nat.mul_add d x d]
      have hc : d * x = x * d := Nat.mul_comm d x
      omega
    · have hd : ∃ d, x = y + d := ⟨x - y, by omega⟩
      rcases hd with ⟨d, rfl⟩
      rw [Nat.add_mul y d y, Nat.add_mul y d (y + d), Nat.mul_add y y d, Nat.mul_add d y d]
      have hc : d * y = y * d := Nat.mul_comm d y
      omega
  -- Direct polynomial expansion + two elementary squares (a - 104)^2 and (a - 112)^2
  have hsq104 : 208 * a ≤ a * a + 10816 := by
    have := h1 a 104
    omega
  have hsq112 : 224 * a ≤ a * a + 12544 := by
    have := h1 a 112
    omega
  have hmul1 : (a * a + 21 * a) * (208 * a) ≤ (a * a + 21 * a) * (a * a + 10816) :=
    Nat.mul_le_mul_left (a * a + 21 * a) hsq104
  have hmul2 : 272 * (224 * a) ≤ 272 * (a * a + 12544) :=
    Nat.mul_le_mul_left 272 hsq112
  -- Expand both sides cleanly into monomials a^4, a^3, a^2, a
  let a2 := a * a
  let a3 := a * a * a
  let a4 := a2 * a2
  have ha2 : a2 = a * a := rfl
  have ha3 : a3 = a * a * a := rfl
  have ha4 : a4 = a2 * a2 := rfl
  have hexp_lhs : (a2 + 28 * a + 2968) * (a2 + 28 * a + 2968) =
      a4 + 56 * a3 + 6720 * a2 + 166208 * a + 8809024 := by
    have h_a2a : a2 * a = a3 := rfl
    have h_aa2 : a * a2 = a3 := by
      rw [ha2, ha3, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have c1 : a2 * (28 * a) = 28 * a3 := by rw [Nat.mul_left_comm, h_a2a]
    have c2 : (28 * a) * a2 = 28 * a3 := by rw [Nat.mul_assoc, h_aa2]
    have c3 : (28 * a) * (28 * a) = 784 * a2 := by
      calc (28 * a) * (28 * a) = 28 * (a * (28 * a)) := Nat.mul_assoc 28 a (28 * a)
        _ = 28 * (28 * (a * a)) := by rw [Nat.mul_left_comm a 28 a]
        _ = 784 * a2 := by rw [← Nat.mul_assoc, ← ha2]
    have c4 : a2 * 2968 = 2968 * a2 := Nat.mul_comm _ _
    have c5 : (28 * a) * 2968 = 83104 * a := by
      rw [Nat.mul_comm (28 * a) 2968, ← Nat.mul_assoc]
    have c6 : 2968 * (28 * a) = 83104 * a := by rw [← Nat.mul_assoc]
    rw [c1, c2, c3, c4, c5, c6]
    omega
  have hexp_m1L : (a2 + 21 * a) * (208 * a) = 208 * a3 + 4368 * a2 := by
    rw [Nat.add_mul]
    have c1 : a2 * (208 * a) = 208 * a3 := Nat.mul_left_comm a2 208 a
    have c2 : (21 * a) * (208 * a) = 4368 * a2 := by
      calc (21 * a) * (208 * a) = 21 * (a * (208 * a)) := Nat.mul_assoc 21 a (208 * a)
        _ = 21 * (208 * (a * a)) := by rw [Nat.mul_left_comm a 208 a]
        _ = 4368 * a2 := by rw [← Nat.mul_assoc, ← ha2]
    rw [c1, c2]
  have hexp_m1R : (a2 + 21 * a) * (a2 + 10816) = a4 + 21 * a3 + 10816 * a2 + 227136 * a := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have c1 : (21 * a) * a2 = 21 * a3 := by rw [Nat.mul_assoc, ha2, ha3, Nat.mul_assoc]
    have c2 : a2 * 10816 = 10816 * a2 := Nat.mul_comm _ _
    have c3 : (21 * a) * 10816 = 227136 * a := by
      rw [Nat.mul_comm (21 * a) 10816, ← Nat.mul_assoc]
    rw [c1, c2, c3]
    omega
  change 243 * a3 < (a2 + 28 * a + 2968) * (a2 + 28 * a + 2968)
  change (a2 + 21 * a) * (208 * a) ≤ (a2 + 21 * a) * (a2 + 10816) at hmul1
  change 272 * (224 * a) ≤ 272 * (a2 + 12544) at hmul2
  rw [hexp_lhs]
  rw [hexp_m1L, hexp_m1R] at hmul1
  omega
