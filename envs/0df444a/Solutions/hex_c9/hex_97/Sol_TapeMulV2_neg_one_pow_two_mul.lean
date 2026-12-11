-- Prove2me | solution 1 for TapeMulV2.neg_one_pow_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:36.310249+00:00
-- url     : https://prove2.me/submissions/8879b86c-f39d-4372-a6cd-165b8dae1088

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat


theorem solution (k : Nat) : (-1 : Int) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
