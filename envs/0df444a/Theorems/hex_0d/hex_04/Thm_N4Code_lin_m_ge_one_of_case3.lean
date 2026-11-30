-- Prove2me | Theorems.hex_0d.hex_04.Thm_N4Code_lin_m_ge_one_of_case3
-- name    : N4Code.lin_m_ge_one_of_case3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:57.972472+00:00
-- url     : https://prove2.me/theorems/0d042d1f-5e6c-413a-adbd-265fa173c79a
-- title:
--   N4 Code: lin m ge one of case3
-- statement:
--   In the strict case-3 sub-case, `m = (n3+n6−1)/2 ≥ 1`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5720-L5724
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5720-L5724

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.lin_m_ge_one_of_case3 {n3 n5 n6 m : ℕ} (hgt : n5 + 1 < n3)
    (hm : n3 + n6 = 2 * m + 1) : 1 ≤ m := by sorry
