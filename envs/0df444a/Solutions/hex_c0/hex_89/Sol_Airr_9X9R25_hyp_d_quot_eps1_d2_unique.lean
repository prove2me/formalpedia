-- Prove2me | solution 1 for Airr_9X9R25.hyp_d_quot_eps1_d2_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:33:44.948333+00:00
-- url     : https://prove2.me/submissions/25b4f1aa-3ddd-4083-9c04-070d43b269bf

import Theorems.hex_6d.hex_98.Thm_Airr_9X9R25_quot_eps1_no_collapse_from_bound

open Airr_9X9R25

theorem solution (a n : Nat) (ha : 1 ≤ a) (hn : 4 ≤ n) :
    (a - 1) * (2 * (4 * n) - 2 - 8) = a * (4 * n) ↔ (a = 3 ∧ n = 5) := by
  constructor
  · intro heq
    by_cases hn5 : n = 5
    · subst hn5
      have hmul : (a - 1) * 30 = a * 30 - 30 := by rw [Nat.sub_mul, Nat.one_mul]
      have hge30 : 30 ≤ a * 30 := Nat.le_mul_of_pos_left 30 ha
      omega
    · by_cases hn4 : n = 4
      · subst hn4
        have hmul : (a - 1) * 22 = a * 22 - 22 := by rw [Nat.sub_mul, Nat.one_mul]
        have hge22 : 22 ≤ a * 22 := Nat.le_mul_of_pos_left 22 ha
        omega
      · have hn6 : 6 ≤ n := by omega
        have hbd : 2 * 8 + 4 < 4 * n := by omega
        have hneq := quot_eps1_no_collapse_from_bound a 8 (4 * n) ha hbd
        exact False.elim (hneq heq)
  · rintro ⟨rfl, rfl⟩
    decide
