-- Prove2me | Theorems.hex_46.hex_37.Thm_N4Code_swapVal36_idem
-- name    : N4Code.swapVal36_idem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:38:21.126808+00:00
-- url     : https://prove2.me/theorems/4637b061-5967-4238-a412-59d4ca91d39d
-- title:
--   N4 Code: swap Val36 idem
-- statement:
--   `swapVal36` is an involution.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3385-L3386
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3385-L3386

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.swapVal36_idem (i : ℕ) : swapVal36 (swapVal36 i) = i := by sorry
