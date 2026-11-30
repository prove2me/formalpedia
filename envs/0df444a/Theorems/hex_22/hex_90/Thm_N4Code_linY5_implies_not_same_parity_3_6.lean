-- Prove2me | Theorems.hex_22.hex_90.Thm_N4Code_linY5_implies_not_same_parity_3_6
-- name    : N4Code.linY5_implies_not_same_parity_3_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:03.354355+00:00
-- url     : https://prove2.me/theorems/2290c787-7cd2-4d1b-9696-a7e4770afa24
-- title:
--   N4 Code: lin Y5 implies not same parity 3 6
-- statement:
--   Y5 forces n3 and n6 to have different parity.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3079-L3086
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3079-L3086

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_implies_not_same_parity_3_6 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3)
    (hy : linY5 (linearCode n3 n5 n6) t y) :
    ¬ (Even n3 ↔ Even n6) := by sorry
