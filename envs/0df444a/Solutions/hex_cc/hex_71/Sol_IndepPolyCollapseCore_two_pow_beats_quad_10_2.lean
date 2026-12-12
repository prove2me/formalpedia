-- Prove2me | solution 2 for IndepPolyCollapseCore.two_pow_beats_quad_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:10:22.879344+00:00
-- url     : https://prove2.me/submissions/411c0d35-4257-4628-9ce0-0c2dd35a194e

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : 10 ≤ m) :
    2 * ((m + 1) * (3 * m + 4)) < 2 ^ m + m := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : 10 ≤ k
      · have ihk := ih hk
        have hmul1 : (k + 1 + 1) * (3 * (k + 1) + 4) = k * (3 * k) + 13 * k + 14 := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
        have hmul2 : 2 * ((k + 1) * (3 * k + 4)) = 2 * (k * (3 * k)) + 14 * k + 8 := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
        have h30 : 30 ≤ 3 * k := by omega
        have hk3 : 300 ≤ k * (3 * k) := Nat.mul_le_mul hk h30
        have hstep : (k + 1 + 1) * (3 * (k + 1) + 4) ≤ 2 * ((k + 1) * (3 * k + 4)) := by
          rw [hmul1, hmul2]
          omega
        have hquad : 2 * ((k + 1 + 1) * (3 * (k + 1) + 4)) ≤
            2 * (2 * ((k + 1) * (3 * k + 4))) :=
          Nat.mul_le_mul_left 2 hstep
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hkeq : k = 9 := by omega
        subst hkeq
        decide
