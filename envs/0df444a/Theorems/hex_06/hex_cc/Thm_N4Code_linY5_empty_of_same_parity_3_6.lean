-- Prove2me | Theorems.hex_06.hex_cc.Thm_N4Code_linY5_empty_of_same_parity_3_6
-- name    : N4Code.linY5_empty_of_same_parity_3_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:23.692536+00:00
-- url     : https://prove2.me/theorems/06cc4869-eedd-4d5a-84a4-832d7a9b5046
-- title:
--   N4 Code: lin Y5 empty of same parity 3 6
-- statement:
--   Same-parity n3,n6 makes Y5 empty.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3385-L3390
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3385-L3390

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY5_empty_of_same_parity_3_6 {n3 n5 n6 : ℕ} (h : Even n3 ↔ Even n6)
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY5 (linearCode n3 n5 n6) t y := by sorry
