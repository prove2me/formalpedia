-- Prove2me | Theorems.hex_36.hex_23.Thm_N4Code_class1_min
-- name    : N4Code.class1_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:04.967024+00:00
-- url     : https://prove2.me/theorems/36238216-bab5-5335-b434-99d3932a1f97
-- title:
--   N4 Code: class1 min
-- statement:
--   Theorem `thm:301` (Theorem 17): Class-I code with min{|3|,|5|,|6|} ∈ {0,1}; replacing a
--   type-1 column by the argmin type is never worse.  The min = 5 and min = 6
--   cases reduce to |3| = min via the `swap12` and 3↔6 equivalences
--   (`class1_min_col6_from_dom`); the canonical |3| = min ∈ {0,1} case is
--   `class1_min_col3` (Class-I-a done, Class-I-b pending).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6888-L7030
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6888-L7030

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_min {n : ℕ} (C : Code n) (t : Fin n) (h : ClassI C) (h0 : C t = col1)
    (hm : min (count C 3) (min (count C 5) (count C 6)) ≤ 1) :
    UniversalBetter (replaceColumn C t (argminType C)) C := by sorry
