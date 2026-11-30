-- Prove2me | Theorems.hex_3b.hex_30.Thm_N4Code_w5Arg_eq
-- name    : N4Code.w5Arg_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:48:20.512601+00:00
-- url     : https://prove2.me/theorems/3b30c3bc-7ffb-482f-ab22-94d5e4a1266d
-- title:
--   N4 Code: w5 Arg eq
-- statement:
--   `w5Arg` is the solution of the Y5 weight equation `eq:5yc2` (with |1| = 1),
--   under the no-underflow bound on `w6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1328-L1352
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1328-L1352

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5Arg_eq {n : ℕ} (C : Code n) (w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hw6lo : (count C 6 - count C 5) / 2 ≤ w6) :
    count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6 := by sorry
