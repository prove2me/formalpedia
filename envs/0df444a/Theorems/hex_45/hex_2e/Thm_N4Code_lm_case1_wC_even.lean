-- Prove2me | Theorems.hex_45.hex_2e.Thm_N4Code_lm_case1_wC_even
-- name    : N4Code.lm_case1_wC_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:24.969602+00:00
-- url     : https://prove2.me/theorems/452ed2f6-5988-4148-b72b-d9cd33061e7b
-- title:
--   N4 Code: lm case1 w C even
-- statement:
--   `lm:all` (Lemma 15) Case-1 core: |1| > 0, columns in {1,3,5,6}, w(c₃⊕c₄) even.  The
--   `thm:even` (Theorem 8) 1→3 flip is never worse; the equality conditions (i)/(ii)/(iii)
--   map to Class-II / Class-III-b / an equivalent Class-III-b code, and if none
--   holds the flip is strictly better (contradicting optimality).
--
--   Paper §III-D, Proof of Lemma 15, p. 148, Case 1: after the row-interchange
--   reductions, "we assume w(c₃⊕c₄) is even since other cases can be transformed
--   to this case by interchanging rows.  Hence, C does not satisfy all the
--   following conditions: [i)] w(c₁⊕c₃) and w(c₂⊕c₃) are odd (else C is Class-II);
--   [ii)] |1|=1, |5|=0, |3| and |6| odd (else Class-III-b); [iii)] |1|=1, |6|=0,
--   |3| and |5| odd (else equivalent to Class-III-b).  Then by Theorem 8, replacing
--   a column of type 1 of C by 3 can give a strictly better code."
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5204-L5250
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5204-L5250

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_case1_wC_even (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (hwC : Even (hammingDist (row2 C) (row3 C)))
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by sorry
