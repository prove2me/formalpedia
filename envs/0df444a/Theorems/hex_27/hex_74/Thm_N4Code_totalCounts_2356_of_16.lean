-- Prove2me | Theorems.hex_27.hex_74.Thm_N4Code_totalCounts_2356_of_16
-- name    : N4Code.totalCounts_2356_of_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:31.183151+00:00
-- url     : https://prove2.me/theorems/27744148-e510-5d4a-8190-33fc3bbefd69
-- title:
--   N4 Code: total Counts 2356 of 16
-- statement:
--   `totalCounts` restricted to {2,3,5,6} equals n when |1|=|4|=0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2673-L2677
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2673-L2677

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_2356_of_16 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc1 : count C 1 = 0) (hc4 : count C 4 = 0) :
    totalCounts C {2,3,5,6} = n := by sorry
