-- Prove2me | solution 2 for YM192Core.one_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:42:14.936555+00:00
-- url     : https://prove2.me/submissions/8f26a7e4-71ac-440f-94f0-5ed621516951

import Theorems.hex_b5.hex_bb.Thm_YM192Core_mul_comm_c
import Theorems.hex_62.hex_20.Thm_YM192Core_mul_one_c

open YM192Core

theorem solution (a : Nat) : 1 * a = a := Eq.trans (mul_comm_c 1 a) (mul_one_c a)
