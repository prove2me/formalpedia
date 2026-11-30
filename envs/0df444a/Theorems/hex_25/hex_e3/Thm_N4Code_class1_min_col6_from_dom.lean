-- Prove2me | Theorems.hex_25.hex_e3.Thm_N4Code_class1_min_col6_from_dom
-- name    : N4Code.class1_min_col6_from_dom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:56.791053+00:00
-- url     : https://prove2.me/theorems/25e3f589-a52b-5447-abff-abb0ace4881d
-- title:
--   N4 Code: class1 min col6 from dom
-- statement:
--   Lift a non-strict comparison of the 3↔6-swapped code to one of the
--   original code, using the 3↔6 code equivalence on both sides.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6792-L6816
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6792-L6816

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_min_col6_from_dom {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hdom : UniversalBetter (replaceColumn (swap36Code C) t col3) (swap36Code C)) :
    UniversalBetter (replaceColumn C t col6) C := by sorry
