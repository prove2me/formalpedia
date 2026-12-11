-- Prove2me | solution 1 for Airr_9X9R25.hyp_strong_odd_d_no_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:34:25.234712+00:00
-- url     : https://prove2.me/submissions/d8418e65-8825-4d49-9ca7-e33b51650784

theorem solution (d j c : Int) (hd : d % 2 = 1) :
    (1 + d - 2 * j) * c ≠ 1 ∧ (1 + d - 2 * j) * c ≠ -1 := by
  have hev : (1 + d - 2 * j) % 2 = 0 := by omega
  have hmod : ((1 + d - 2 * j) * c) % 2 = 0 := by
    rw [Int.mul_emod, hev, Int.zero_mul]
    decide
  constructor <;> intro h <;> rw [h] at hmod <;> contradiction
