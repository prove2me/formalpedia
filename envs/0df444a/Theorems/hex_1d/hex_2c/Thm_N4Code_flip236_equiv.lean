-- Prove2me | Theorems.hex_1d.hex_2c.Thm_N4Code_flip236_equiv
-- name    : N4Code.flip236_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:42.940894+00:00
-- url     : https://prove2.me/theorems/1d2cd4e1-febf-53af-904e-2f7ebf979fd1
-- title:
--   N4 Code: flip236 equiv
-- statement:
--   `flip236` is an equivalence (column flips are part of the equivalence
--   relation).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4562-L4567
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4562-L4567

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.flip236_equiv {n : ℕ} (C : Code n) : Equivalent C (flip236 C) := by sorry
