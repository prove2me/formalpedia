-- Prove2me | Theorems.hex_08.hex_d5.Thm_N4Code_w5Arg_mem_Icc_of_W5mem
-- name    : N4Code.w5Arg_mem_Icc_of_W5mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:59:33.289426+00:00
-- url     : https://prove2.me/theorems/08d5d601-7019-40ac-a811-43c3f2da8594
-- title:
--   N4 Code: w5 Arg mem Icc of W5mem
-- statement:
--   Under `W5mem` and `|3| ≤ |5|`, the eliminated `w5Arg` is a valid weight
--   (so it lies in `Icc 0 |5|`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1356-L1381
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1356-L1381

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5Arg_mem_Icc_of_W5mem {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6)) (h35 : count C 3 ≤ count C 5)
    (hw3 : w3 ≤ count C 3) (hW5 : W5mem C d w3 w6) :
    w5Arg C w6 ∈ Finset.Icc 0 (count C 5) := by sorry
