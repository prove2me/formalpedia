-- Prove2me | Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
-- name    : N4Code.linear_dRow3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:35.9128+00:00
-- url     : https://prove2.me/theorems/3c1ef1e9-4ed5-4020-949a-c7211eb0ed8a
-- title:
--   N4 Code: linear d Row3
-- statement:
--   `d_{row 4}` of a linear code: `(n3 − w3) + (n5 − w5) + w6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L380-L389
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L380-L389

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_dRow3 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y =
      (n3 - w_i (linearCode n3 n5 n6) 3 y) +
        (n5 - w_i (linearCode n3 n5 n6) 5 y) +
          w_i (linearCode n3 n5 n6) 6 y := by sorry
