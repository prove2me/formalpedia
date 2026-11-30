-- Prove2me | Theorems.hex_08.hex_ef.Thm_N4Code_pairwiseMin_mem
-- name    : N4Code.pairwiseMin_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:11.228591+00:00
-- url     : https://prove2.me/theorems/08efae24-38af-4be1-a6b9-e1026c872db1
-- title:
--   N4 Code: pairwise Min mem
-- statement:
--   `pairwiseMin` is attained at some row pair.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L250-L266
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L250-L266

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMin_mem {n : ℕ} (C : Code n) :
    ∃ i j : Fin 4, i ≠ j ∧ pairwiseMin C = hammingDist (row C i) (row C j) := by sorry
