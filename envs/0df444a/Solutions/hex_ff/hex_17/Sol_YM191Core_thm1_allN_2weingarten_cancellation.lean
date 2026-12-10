-- Prove2me | solution 1 for YM191Core.thm1_allN_2weingarten_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:35:28.407395+00:00
-- url     : https://prove2.me/submissions/f0264a17-c104-4462-84fa-b8cac6aa3ccb

import Theorems.hex_57.hex_af.Thm_YM191Core_add_assoc_c
import Theorems.hex_b9.hex_9d.Thm_YM191Core_left_distrib_c
import Theorems.hex_13.hex_8b.Thm_YM191Core_succ_add_c
import Theorems.hex_7c.hex_cb.Thm_YM191Core_three_mul_c
import Theorems.hex_0e.hex_dc.Thm_YM191Core_two_mul_c

open YM191Core

theorem solution (x : Nat) :
    (2 * (x + 1) + 2 = 2 * x + 4) ∧
    (2 * (2 * x + 1) + 2 * x = 2 * (3 * x + 1)) := by
  constructor
  · rw [left_distrib_c 2 x 1, add_assoc_c]
  · rw [← left_distrib_c 2 (2 * x + 1) x]
    apply congrArg (2 * ·)
    rw [two_mul_c, three_mul_c, succ_add_c (x + x) x]
