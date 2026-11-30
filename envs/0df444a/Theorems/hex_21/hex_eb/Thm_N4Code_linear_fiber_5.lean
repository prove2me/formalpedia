-- Prove2me | Theorems.hex_21.hex_eb.Thm_N4Code_linear_fiber_5
-- name    : N4Code.linear_fiber_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:16.224554+00:00
-- url     : https://prove2.me/theorems/21eb28c2-f15f-4a43-8914-0020d519fe7f
-- title:
--   N4 Code: linear fiber 5
-- statement:
--   The type-5 columns of `linearCode n3 n5 n6` are exactly positions
--   `n3 ≤ t < n3 + n5`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L83-L106
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L83-L106

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_fiber_5 {n3 n5 n6 : ℕ} :
    fiber (linearCode n3 n5 n6) 5 =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
        (fun t => n3 ≤ t.val ∧ t.val < n3 + n5) := by sorry
