-- Prove2me | Theorems.hex_09.hex_8d.Thm_N4Code_linCode_hDist_23
-- name    : N4Code.linCode_hDist_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:23:54.62519+00:00
-- url     : https://prove2.me/theorems/098ddb7c-c4d4-5852-9ba5-3ff89ad7ead0
-- title:
--   N4 Code: lin Code h Dist 23
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 3,4 (d23 = b+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L203-L208
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L203-L208

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_23 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨2, by decide⟩) (row (linCode a b c hsum) ⟨3, by decide⟩) = b + c := by sorry
