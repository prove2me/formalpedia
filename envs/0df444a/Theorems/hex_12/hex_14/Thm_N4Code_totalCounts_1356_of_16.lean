-- Prove2me | Theorems.hex_12.hex_14.Thm_N4Code_totalCounts_1356_of_16
-- name    : N4Code.totalCounts_1356_of_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:28.649467+00:00
-- url     : https://prove2.me/theorems/121428c7-8f82-4c20-80f9-b49468cbf0d8
-- title:
--   N4 Code: total Counts 1356 of 16
-- statement:
--   `totalCounts` restricted to {1,3,5,6} equals n when |2|=|4|=0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2687-L2691
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2687-L2691

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_1356_of_16 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc2 : count C 2 = 0) (hc4 : count C 4 = 0) :
    totalCounts C {1,3,5,6} = n := by sorry
