-- Prove2me | solution 1 for YM200.thm5_zero2loop_su3_exact_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:10:49.043481+00:00
-- url     : https://prove2.me/submissions/482266ed-fa41-4dbd-a266-311b54726481

import Theorems.hex_28.hex_60.Thm_YM200_lt_of_add_witness

open YM200

theorem solution :
    (387242 * 9375 < 15 * 156250000 + 11 * 116967659) /\
    (748593 * 625 < 116967659 * 4) /\
    (1497 * 500 < 748593) /\
    (1141 * 3497 < 1996 * 2000) :=
  And.intro (lt_of_add_witness 498 rfl)
  (And.intro (lt_of_add_witness 10 rfl)
  (And.intro (lt_of_add_witness 92 rfl)
             (lt_of_add_witness 1922 rfl)))
