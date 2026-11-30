-- Prove2me | Theorems.hex_0a.hex_47.Thm_N4Code_linCode_hDist_02
-- name    : N4Code.linCode_hDist_02
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:27.190512+00:00
-- url     : https://prove2.me/theorems/0a47b7cb-2256-44d6-80d4-629d0b3dfd75
-- title:
--   N4 Code: lin Code h Dist 02
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 1,3 (d02 = a+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L171-L176
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L171-L176

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_02 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨0, by decide⟩) (row (linCode a b c hsum) ⟨2, by decide⟩) = a + c := by sorry
