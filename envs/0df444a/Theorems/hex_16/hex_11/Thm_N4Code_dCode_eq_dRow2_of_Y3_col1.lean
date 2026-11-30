-- Prove2me | Theorems.hex_16.hex_11.Thm_N4Code_dCode_eq_dRow2_of_Y3_col1
-- name    : N4Code.dCode_eq_dRow2_of_Y3_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:11.560843+00:00
-- url     : https://prove2.me/theorems/16112f7a-d378-52ee-8519-587139d4b9d8
-- title:
--   N4 Code: d Code eq d Row2 of Y3 col1
-- statement:
--   On `Y3`, the old-code distance is attained by row 2 (paper §7.1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L195-L208
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L195-L208

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.dCode_eq_dRow2_of_Y3_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y3 C t y) : dCode C y = dRow C 2 y := by sorry
