-- Prove2me | Theorems.hex_06.hex_f1.Thm_N4Code_linCode_hDist_01
-- name    : N4Code.linCode_hDist_01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:22.334435+00:00
-- url     : https://prove2.me/theorems/06f191a2-d134-410e-bcc9-833a0424c575
-- title:
--   N4 Code: lin Code h Dist 01
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 1,2 (d01 = b+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L163-L168
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L163-L168

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_01 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨0, by decide⟩) (row (linCode a b c hsum) ⟨1, by decide⟩) = b + c := by sorry
