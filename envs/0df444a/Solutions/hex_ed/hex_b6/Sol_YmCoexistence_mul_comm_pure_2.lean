-- Prove2me | solution 2 for YmCoexistence.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:25:10.214744+00:00
-- url     : https://prove2.me/submissions/63f493f2-c5c9-434c-aa6a-60c1eb2cc465

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_7d.hex_a4.Thm_YmCoexistence_mul_succ_pure
import Theorems.hex_15.hex_ab.Thm_YmCoexistence_mul_zero_pure
import Theorems.hex_d1.hex_6c.Thm_YmCoexistence_succ_mul_pure
import Theorems.hex_4f.hex_e3.Thm_YmCoexistence_zero_mul_pure

open YmCoexistence

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero =>
    rw [mul_zero_pure, zero_mul_pure]
  | succ k ih =>
    rw [mul_succ_pure, succ_mul_pure, ih]
