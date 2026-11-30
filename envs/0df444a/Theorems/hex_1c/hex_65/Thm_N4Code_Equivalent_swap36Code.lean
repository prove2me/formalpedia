-- Prove2me | Theorems.hex_1c.hex_65.Thm_N4Code_Equivalent_swap36Code
-- name    : N4Code.Equivalent_swap36Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:00:41.962103+00:00
-- url     : https://prove2.me/theorems/1c65b328-e5c5-4a3a-84e5-35542066d53c
-- title:
--   N4 Code: Equivalent swap36 Code
-- statement:
--   For a Class-I (types {1,3,5,6}) code, the 3↔6 column swap is an equivalence
--   (swap rows 1↔3 and flip the type-3/6 columns).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3364-L3378
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3364-L3378

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Equivalent_swap36Code {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    Equivalent C (swap36Code C) := by sorry
