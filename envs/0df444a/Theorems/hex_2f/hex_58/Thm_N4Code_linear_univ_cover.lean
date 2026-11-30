-- Prove2me | Theorems.hex_2f.hex_58.Thm_N4Code_linear_univ_cover
-- name    : N4Code.linear_univ_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:05.152164+00:00
-- url     : https://prove2.me/theorems/2f588b05-9be5-4ebb-9c2e-ac96ce4bf11f
-- title:
--   N4 Code: linear univ cover
-- statement:
--   Every position of a linear code is a type-3, type-5, or type-6 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2257-L2269
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2257-L2269

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_univ_cover {n3 n5 n6 : ℕ} :
    (Finset.univ : Finset (Fin (n3 + n5 + n6))) =
      fiber (linearCode n3 n5 n6) 3 ∪ fiber (linearCode n3 n5 n6) 5 ∪
        fiber (linearCode n3 n5 n6) 6 := by sorry
