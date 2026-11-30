-- Prove2me | Theorems.hex_20.hex_1f.Thm_N4Code_w5_eq_w5ArgY3_of_Y3WeightCondB
-- name    : N4Code.w5_eq_w5ArgY3_of_Y3WeightCondB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:12:41.513172+00:00
-- url     : https://prove2.me/theorems/201fc8bd-ff8d-458b-9f1c-a5a293caedc3
-- title:
--   N4 Code: w5 eq w5 Arg Y3 of Y3 Weight Cond B
-- statement:
--   The Y3 B-case weight equation determines `w5` as `w5ArgY3 C w3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1389-L1401
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1389-L1401

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5_eq_w5ArgY3_of_Y3WeightCondB {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (h : Y3WeightCondB C w3 w5 w6) :
    w5 = w5ArgY3 C w3 := by sorry
