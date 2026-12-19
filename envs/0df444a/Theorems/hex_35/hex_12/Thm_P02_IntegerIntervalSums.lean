-- Prove2me | Theorems.hex_35.hex_12.Thm_P02_IntegerIntervalSums
-- name    : P02_IntegerIntervalSums
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:04:45.813569+00:00
-- url     : https://prove2.me/theorems/3512f712-1bcf-5e0d-a662-8832a3c5bf9e
-- title:
--   Sums of closed integer intervals have no gaps
-- statement:
--   For any finite list of pairs of integers (lo, hi) with lo ≤ hi for each pair, an integer t can be written as the sum of one integer from each closed interval [lo, hi] if and only if the sum of all lower endpoints is at most t and t is at most the sum of all upper endpoints. The empty list has exactly the feasible target 0. This concerns feasibility only, not state counting, dynamic programming, running time, or a solution to P02.
-- source:
--   Historical P13 workbench A/p02-integer-interval-projection/Code.lean, P02Intervals.feasible_iff (source SHA-256 46d9106611f87ad1a613355d3152e61b323abc74d97ac40a82d111397e201383); scope from PROOF-SCOPE.md.

import Definitions.hex_f0.hex_c3.Def_P02_IntegerIntervalSumsModel

theorem P02_IntegerIntervalSums : P02Intervals.Statement := by sorry
