-- Prove2me | solution 1 for YM198.thm1_su13_shatters_dk_pi_squared_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:18:15.798012+00:00
-- url     : https://prove2.me/submissions/2486b3f6-b382-4b71-99e9-4525d0118110

import Theorems.hex_7f.hex_8f.Thm_YM198_lt_of_sub_succ

open YM198

theorem solution :
    (9869 * 100000 < 31415 * 31415) ∧
    (100000 * 1000 < 10135 * 9869) ∧
    (100000 * 1000 < 10153 * 9869) ∧
    (10135 * 9869 < 10153 * 9869) :=
  ⟨lt_of_sub_succ (9869 * 100000) (31415 * 31415) 2224 rfl,
   lt_of_sub_succ (100000 * 1000) (10135 * 9869) 22314 rfl,
   lt_of_sub_succ (100000 * 1000) (10153 * 9869) 199956 rfl,
   lt_of_sub_succ (10135 * 9869) (10153 * 9869) 177641 rfl⟩
