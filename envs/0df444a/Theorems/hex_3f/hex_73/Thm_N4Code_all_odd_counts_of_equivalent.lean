-- Prove2me | Theorems.hex_3f.hex_73.Thm_N4Code_all_odd_counts_of_equivalent
-- name    : N4Code.all_odd_counts_of_equivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:46.454547+00:00
-- url     : https://prove2.me/theorems/3f737c5c-df14-40b1-a1e1-ddb836b89951
-- title:
--   N4 Code: all odd counts of equivalent
-- statement:
--   `thm:linearopt` (Theorem 2) C0-case engine: equivalence between linear codes preserves
--   "all three counts |3|,|5|,|6| are odd".
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9402-L9461
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9402-L9461

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.all_odd_counts_of_equivalent {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') :
    (Odd (count C 3) ∧ Odd (count C 5) ∧ Odd (count C 6)) →
      (Odd (count C' 3) ∧ Odd (count C' 5) ∧ Odd (count C' 6)) := by sorry
