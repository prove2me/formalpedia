-- Prove2me | solution 1 for YM194Core.right_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:57:25.574227+00:00
-- url     : https://prove2.me/submissions/02beade8-bd51-450f-acc7-60da4c06f2aa

import Theorems.hex_f5.hex_2d.Thm_YM194Core_left_distrib_c
import Theorems.hex_cc.hex_e5.Thm_YM194Core_mul_comm_c

open YM194Core

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := mul_comm_c (a + b) c
    _ = c * a + c * b := left_distrib_c c a b
    _ = a * c + b * c := Eq.trans (congrArg (· + c * b) (mul_comm_c c a)) (congrArg (a * c + ·) (mul_comm_c c b))
