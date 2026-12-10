-- Prove2me | solution 1 for YM201.thm3_su4_su5_su6_sixth_moment_anomalies
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:39:05.573461+00:00
-- url     : https://prove2.me/submissions/e479f40e-7fab-41de-bf4d-8453c1150f9d

import Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness

open YM201

theorem solution :
    (20 * 6 = 120) /\
    (120 + 2 * 6 * 4 = 168) /\
    (120 + 2 * 1 = 122) /\
    (120 < 122) /\
    (122 < 168) :=
  And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro (lt_of_add_witness 1 rfl) (lt_of_add_witness 45 rfl))))
