-- Prove2me | Theorems.hex_1d.hex_0a.Thm_N4Code_count_swap12Code
-- name    : N4Code.count_swap12Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:58:12.843146+00:00
-- url     : https://prove2.me/theorems/1d0a4cd6-a3f8-539d-8428-319bc9738697
-- title:
--   N4 Code: count swap12 Code
-- statement:
--   `swap12` turns type-5 columns into type-3 columns, so the counts match.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L961-L966
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L961-L966

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap12Code {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap12Code C) 3 = count C 5 := by sorry
