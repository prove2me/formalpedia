-- Prove2me | solution 1 for YM228.two_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:20:51.451229+00:00
-- url     : https://prove2.me/submissions/08ce2d21-2ac1-4b23-b3d8-1d04186e3afa

import Theorems.hex_a0.hex_fc.Thm_YM228_one_mul_z
import Theorems.hex_5b.hex_7b.Thm_YM228_succ_mul_z

open YM228

theorem solution (x : Nat) : 2 * x = x + x :=
  Eq.trans (succ_mul_z 1 x) (congrArg (· + x) (one_mul_z x))
