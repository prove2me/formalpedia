-- Prove2me | Theorems.hex_15.hex_db.Thm_N4Code_replace_linear_3_5_equiv
-- name    : N4Code.replace_linear_3_5_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:05.995372+00:00
-- url     : https://prove2.me/theorems/15db7100-8155-523d-83db-594b478859d5
-- title:
--   N4 Code: replace linear 3 5 equiv
-- statement:
--   `replaceColumn (C(n3,n5,n6)) 0 col5` is equivalent to the canonical
--   `C(n3−1,n5+1,n6)` (swap the replaced first column with the first remaining
--   type-3 column).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5831-L5962
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5831-L5962

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.replace_linear_3_5_equiv (n3 n5 n6 : ℕ) (hn3 : 0 < n3) :
    let n := n3 + n5 + n6
    Equivalent (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (cast (congrArg Code (by omega : (n3 - 1) + (n5 + 1) + n6 = n))
        (linearCode (n3 - 1) (n5 + 1) n6)) := by sorry
