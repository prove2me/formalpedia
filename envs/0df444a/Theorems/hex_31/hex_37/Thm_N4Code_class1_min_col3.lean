-- Prove2me | Theorems.hex_31.hex_37.Thm_N4Code_class1_min_col3
-- name    : N4Code.class1_min_col3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:54.63321+00:00
-- url     : https://prove2.me/theorems/3137b3be-77fc-4cc4-886c-5887d4716054
-- title:
--   N4 Code: class1 min col3
-- statement:
--   `thm:301` (Theorem 17) canonical case: |3| = min ∈ {0,1} with |1| odd (general);
--   replacing the type-1 column by `col3` is never worse.  Class-I-a (|3| = 0)
--   uses the ψ ≥ 0 machinery (`class1_psi_nonneg_c3zero`); Class-I-b (|3| = 1)
--   uses `class1_psi_nonneg_c3one` (eq. of2/of4 upper bounds, eq. sa_5/sa_6
--   lower bounds, and the two containments).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6755-L6788
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6755-L6788

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_min_col3 {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (_h35 : count C 3 ≤ count C 5) (_h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (h3le1 : count C 3 ≤ 1) :
    UniversalBetter (replaceColumn C t col3) C := by sorry
