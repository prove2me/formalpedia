-- Prove2me | Theorems.hex_3f.hex_cf.Thm_N4Code_pairwiseMin_equiv
-- name    : N4Code.pairwiseMin_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:35.944053+00:00
-- url     : https://prove2.me/theorems/3fcff88d-25d8-4224-8c80-536e7f5878eb
-- title:
--   N4 Code: pairwise Min equiv
-- statement:
--   `pairwiseMin` is invariant under equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L269-L291
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L269-L291

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.pairwiseMin_equiv {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    pairwiseMin C = pairwiseMin C' := by sorry
