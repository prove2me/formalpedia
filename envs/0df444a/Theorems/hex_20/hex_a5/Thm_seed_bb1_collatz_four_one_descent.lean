-- Prove2me | Theorems.hex_20.hex_a5.Thm_seed_bb1_collatz_four_one_descent
-- name    : seed_bb1_collatz_four_one_descent
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:08:08.799149+00:00
-- url     : https://prove2.me/theorems/20a5bd46-df06-550f-ba00-90ac56b778e4
-- title:
--   Three-step Collatz descent for 4k+1
-- statement:
--   For every positive natural number k, three applications of the standard Collatz map to 4k+1 yield 3k+1, strictly smaller than 4k+1.
-- source:
--   https://github.com/kdurepo/seed/blob/291e112ef32cf95f7c91ed8dbd777ab54d24b385/research/BB1Progress.lean

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem seed_bb1_collatz_four_one_descent (k : Nat) (hk : 0 < k) :
    (step^[3]) (4*k+1) < 4*k+1 := by sorry
