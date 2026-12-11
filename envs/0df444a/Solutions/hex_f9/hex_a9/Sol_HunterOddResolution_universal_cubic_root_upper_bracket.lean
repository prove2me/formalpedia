-- Prove2me | solution 1 for HunterOddResolution.universal_cubic_root_upper_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:51:15.817742+00:00
-- url     : https://prove2.me/submissions/b6f6d9e2-a070-4f81-9b6f-d570e1c509f3

theorem solution (r : Nat) (hr : 1 ≤ r) :
    6 * r * r * r < r * (r + 1) + 3 * r * (r + 1) + 6 * r * r * r := by
  have hpos : 0 < r * (r + 1) + 3 * r * (r + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.succ_pos r)) (Nat.le_add_right _ _)
  exact Nat.lt_add_of_pos_left hpos
