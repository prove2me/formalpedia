-- Prove2me | Theorems.hex_05.hex_d6.Thm_P04BTheorem
-- name    : P04BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:02:19.611497+00:00
-- url     : https://prove2.me/theorems/05d699ce-a552-5b59-8448-542f5a707746
-- title:
--   Exact capacity of bounded-round adaptive prefix-existence queries
-- statement:
--   For a negative word of length L, prefix-existence answers encode a first-missing threshold with L+1 possibilities, each realizable by a finite positive set. In r adaptive batches of worst-case total budget q the number of distinguishable thresholds is at most the maximum product of (b_i+1) over r nonnegative integer budgets summing to at most q. Every interval of that many thresholds can be separated. Some maximizing vector has entries differing by at most one.
-- source:
--   P04, threshold oracle, 20261206.

import Definitions.hex_68.hex_e1.Def_P04BResult

theorem P04BTheorem : P04BResult.Exact := by sorry
