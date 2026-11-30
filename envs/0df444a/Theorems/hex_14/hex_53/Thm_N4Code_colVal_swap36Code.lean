-- Prove2me | Theorems.hex_14.hex_53.Thm_N4Code_colVal_swap36Code
-- name    : N4Code.colVal_swap36Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:54:36.708705+00:00
-- url     : https://prove2.me/theorems/1453b6cd-a45c-48d0-adbf-7884b9b9793b
-- title:
--   N4 Code: col Val swap36 Code
-- statement:
--   `colVal` of the 3↔6-swapped column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3389-L3397
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3389-L3397

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.colVal_swap36Code {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (u : Fin n) :
    colVal (swap36Code C u) = swapVal36 (colVal (C u)) := by sorry
