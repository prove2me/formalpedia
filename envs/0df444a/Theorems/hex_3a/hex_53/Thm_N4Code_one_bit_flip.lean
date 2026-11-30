-- Prove2me | Theorems.hex_3a.hex_53.Thm_N4Code_one_bit_flip
-- name    : N4Code.one_bit_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:13.415976+00:00
-- url     : https://prove2.me/theorems/3a53edfb-d265-5c52-a518-ed5467b0d2fa
-- title:
--   N4 Code: one bit flip
-- statement:
--   Theorem `thm:even` (Theorem 8) (1-bit flip): replacing a type-1 column by type 3,
--   with w(c3 ⊕ c4) even, is never worse; equality iff (i), (ii), or (iii).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1973-L1991
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1973-L1991

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_bit_flip {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (h07 : Columns07 C) :
    UniversalBetter C' C ∧
      (UniversalEqual C' C ↔
        (Odd (hammingDist (row0 C) (row2 C)) ∧
          Odd (hammingDist (row1 C) (row2 C))) ∨
        (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
            count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
        (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 6 = 0 ∧
            count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5))) := by sorry
