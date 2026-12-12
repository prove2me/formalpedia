-- Prove2me | solution 1 for MacWilliamsChi2Coding.Q.ofNat_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:40:17.067913+00:00
-- url     : https://prove2.me/submissions/7aefce83-2b22-4bb9-9e7d-ad40ec8c188d

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (c1 c2 : Nat) (y : Q) :
    Q.le (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) (Q.mul (Q.ofNat (c1 + c2)) y) ∧
    Q.le (Q.mul (Q.ofNat (c1 + c2)) y) (Q.add (Q.mul (Q.ofNat c1) y) (Q.mul (Q.ofNat c2) y)) := by
  simp only [Q.le, Q.add, Q.mul, Q.ofNat, Int.natCast_add, Int.natCast_mul]
  constructor <;> apply Int.le_of_eq <;> grind
