-- Prove2me | Theorems.hex_15.hex_9f.Thm_N4Code_class1_one_col3_strict_eq
-- name    : N4Code.class1_one_col3_strict_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:44:32.862443+00:00
-- url     : https://prove2.me/theorems/159fa227-62d0-450b-9092-7a0cde2d0219
-- title:
--   N4 Code: class1 one col3 strict eq
-- statement:
--   `thm:11` (Theorem 16) canonical equality case: |1| = 1, |3| = min > 0 and |3| = |6|
--   (covering in particular n = 4 with |3| = |5| = |6| = 1); replacing the type-1
--   column by `col3` is strictly better.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3038-L3078
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3038-L3078

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_one_col3_strict_eq {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hpos : 0 < count C 3) (heq : count C 3 = count C 6) :
    UniversalStrictBetter (replaceColumn C t col3) C := by sorry
