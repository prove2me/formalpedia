-- Prove2me | solution 2 for IndepPolyCollapseCore.exp_dominates_quad_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:09:54.755351+00:00
-- url     : https://prove2.me/submissions/0adb6bbb-45f0-4164-919b-26d30e803966

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : 4 ≤ m) :
    6 * ((2 ^ m + m) * (2 ^ m + m)) < 2 ^ (3 * m) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : 4 ≤ k
      · have ihk := ih hk
        have h1 : 2 ^ (k + 1) + (k + 1) ≤ 2 * (2 ^ k + k) := by
          rw [Nat.pow_succ]
          omega
        have hsq : (2 ^ (k + 1) + (k + 1)) * (2 ^ (k + 1) + (k + 1)) ≤
            (2 * (2 ^ k + k)) * (2 * (2 ^ k + k)) := Nat.mul_le_mul h1 h1
        have h2s : (2 * (2 ^ k + k)) * (2 * (2 ^ k + k)) = 4 * ((2 ^ k + k) * (2 ^ k + k)) := by
          rw [Nat.mul_assoc 2 (2 ^ k + k) (2 * (2 ^ k + k)),
              Nat.mul_left_comm (2 ^ k + k) 2 (2 ^ k + k),
              ← Nat.mul_assoc 2 2 ((2 ^ k + k) * (2 ^ k + k))]
        have hmul : 6 * ((2 ^ (k + 1) + (k + 1)) * (2 ^ (k + 1) + (k + 1))) ≤
            6 * (4 * ((2 ^ k + k) * (2 ^ k + k))) := by
          apply Nat.mul_le_mul_left 6
          rw [← h2s]
          exact hsq
        have h46 : 6 * (4 * ((2 ^ k + k) * (2 ^ k + k))) =
            4 * (6 * ((2 ^ k + k) * (2 ^ k + k))) := by
          rw [← Nat.mul_assoc 6 4 ((2 ^ k + k) * (2 ^ k + k)),
              Nat.mul_comm 6 4,
              Nat.mul_assoc 4 6 ((2 ^ k + k) * (2 ^ k + k))]
        have h6 : 6 * ((2 ^ (k + 1) + (k + 1)) * (2 ^ (k + 1) + (k + 1))) ≤
            4 * (6 * ((2 ^ k + k) * (2 ^ k + k))) := by
          rw [← h46]
          exact hmul
        have h3 : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by
          have hexp : 3 * (k + 1) = 3 * k + 3 := by omega
          rw [hexp, Nat.pow_add, Nat.mul_comm (2 ^ (3 * k)) (2 ^ 3)]
        omega
      · have hkeq : k = 3 := by omega
        subst hkeq
        decide
