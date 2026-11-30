-- Prove2me | Theorems.hex_02.hex_cf.Thm_N4Code_weight04Count_c0form
-- name    : N4Code.weight04Count_c0form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:07:22.547582+00:00
-- url     : https://prove2.me/theorems/02cfb9a7-8c85-57a3-81c5-ddc9edbed392
-- title:
--   N4 Code: weight04 Count c0form
-- statement:
--   A C0-form code's weight-0/4 columns are exactly its type-0 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L614-L636
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L614-L636

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.weight04Count_c0form {n : ℕ} (C : Code n) (h : C0form C) :
    weight04Count C = count C 0 := by sorry
