-- Prove2me | Theorems.hex_1c.hex_c9.Thm_N4Code_swapVal12_idem
-- name    : N4Code.swapVal12_idem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:58:27.550539+00:00
-- url     : https://prove2.me/theorems/1cc9e0d3-9ee7-40f6-91a8-db2dc9e34d04
-- title:
--   N4 Code: swap Val12 idem
-- statement:
--   `swapVal12` is an involution.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L942-L943
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L942-L943

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.swapVal12_idem (i : ℕ) : swapVal12 (swapVal12 i) = i := by sorry
