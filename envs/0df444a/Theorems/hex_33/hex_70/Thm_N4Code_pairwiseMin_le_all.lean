-- Prove2me | Theorems.hex_33.hex_70.Thm_N4Code_pairwiseMin_le_all
-- name    : N4Code.pairwiseMin_le_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:43:22.885592+00:00
-- url     : https://prove2.me/theorems/337097e7-1d21-5dee-987a-89e41a8ca97a
-- title:
--   N4 Code: pairwise Min le all
-- statement:
--   `pairwiseMin` is at most every distance between two distinct rows.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L245-L247
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L245-L247

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMin_le_all {n : ℕ} (C : Code n) {i j : Fin 4} (hij : i ≠ j) :
    pairwiseMin C ≤ hammingDist (row C i) (row C j) := by sorry
