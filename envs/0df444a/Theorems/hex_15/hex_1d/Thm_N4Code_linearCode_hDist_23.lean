-- Prove2me | Theorems.hex_15.hex_1d.Thm_N4Code_linearCode_hDist_23
-- name    : N4Code.linearCode_hDist_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:22.472051+00:00
-- url     : https://prove2.me/theorems/151d81a6-1775-441c-a5cf-98875a5074cc
-- title:
--   N4 Code: linear Code h Dist 23
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 3,4 (d23 = b+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L144-L160
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L144-L160

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_23 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨2, by decide⟩) (row (linearCode a b c) ⟨3, by decide⟩) = b + c := by sorry
