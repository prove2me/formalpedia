-- Prove2me | Theorems.hex_0c.hex_d6.Thm_N4Code_linY3_nonempty_case2
-- name    : N4Code.linY3_nonempty_case2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:26.703087+00:00
-- url     : https://prove2.me/theorems/0cd6d755-7359-47e9-8cea-c3b7377bfdf5
-- title:
--   N4 Code: lin Y3 nonempty case2
-- statement:
--   Case 2 (same parity, n3 ≥ 2): there is a Y3 witness.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3358-L3370
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3358-L3370

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_nonempty_case2 {n3 n5 n6 : ℕ} (hn3 : n3 ≥ 2) (hpar : SameParity n3 n5 n6) :
    ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by sorry
