-- Prove2me | Theorems.hex_23.hex_44.Thm_N4Code_ClassI_swap36Code
-- name    : N4Code.ClassI_swap36Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:13:47.896457+00:00
-- url     : https://prove2.me/theorems/23446c80-6ef6-43b2-b1cd-9a0035757afe
-- title:
--   N4 Code: Class I swap36 Code
-- statement:
--   `swap36Code C` is Class-I whenever `C` is.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3432-L3455
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3432-L3455

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.ClassI_swap36Code {n : ℕ} (C : Code n) (h : ClassI C) : ClassI (swap36Code C) := by sorry
