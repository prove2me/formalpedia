-- Prove2me | Theorems.hex_47.hex_0e.Thm_N4Code_linCode_ne_equiv_of_count_zero
-- name    : N4Code.linCode_ne_equiv_of_count_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:56.019623+00:00
-- url     : https://prove2.me/theorems/470e7235-7fd7-48f5-8df3-25b2fd7f48b6
-- title:
--   N4 Code: lin Code ne equiv of count zero
-- statement:
--   A `linCode` with a zero count is not equivalent to one with all counts
--   positive (the canonical optimal linear codes for n > 3 have all three counts
--   positive).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L438-L450
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L438-L450

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_of_count_zero {n a b c A B C : ℕ}
    (hsum1 : a + b + c = n) (hsum2 : A + B + C = n)
    (hzero : b = 0 ∨ c = 0) (hpos : 0 < A ∧ 0 < B ∧ 0 < C) :
    ¬ Equivalent (linCode a b c hsum1) (linCode A B C hsum2) := by sorry
