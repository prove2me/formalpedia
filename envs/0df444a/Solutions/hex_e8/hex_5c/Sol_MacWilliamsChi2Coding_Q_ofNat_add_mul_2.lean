-- Prove2me | solution 2 for MacWilliamsChi2Coding.Q.ofNat_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:40:42.514929+00:00
-- url     : https://prove2.me/submissions/cfa5e293-a111-4cae-9603-c6df234e71b8

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (c1 c2 : Nat) (y : Q) :
    Q.le (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) (Q.mul (Q.ofNat (c1 + c2)) y) ∧
    Q.le (Q.mul (Q.ofNat (c1 + c2)) y) (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) := by
  simp only [Q.le, Q.add, Q.mul, Q.ofNat]
  have hcast : ((c1 + c2 : Nat) : Int) = (c1 : Int) + (c2 : Int) := Int.natCast_add _ _
  have hd1 : (((1 * y.den : Nat) : Int)) = (y.den : Int) := by simp
  have hd2 : ((((1 * y.den) * (1 * y.den) : Nat) : Int)) = (y.den : Int) * y.den := by
    rw [Int.natCast_mul, hd1]
  rw [hcast, hd1, hd2, Int.add_mul, Int.add_mul, Int.add_mul]
  have e1 : (c1 : Int) * y.num * y.den * y.den = (c1 : Int) * y.num * (y.den * y.den) := by
    rw [Int.mul_assoc]
  have e2 : (c2 : Int) * y.num * y.den * y.den = (c2 : Int) * y.num * (y.den * y.den) := by
    rw [Int.mul_assoc]
  rw [e1, e2]
  exact ⟨Int.le_refl _, Int.le_refl _⟩
