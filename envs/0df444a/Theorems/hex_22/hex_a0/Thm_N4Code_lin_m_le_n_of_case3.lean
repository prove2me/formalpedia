-- Prove2me | Theorems.hex_22.hex_a0.Thm_N4Code_lin_m_le_n_of_case3
-- name    : N4Code.lin_m_le_n_of_case3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:01.263891+00:00
-- url     : https://prove2.me/theorems/22a0f5cb-46f5-4971-8654-112571b6cc25
-- title:
--   N4 Code: lin m le n of case3
-- statement:
--   In case 3, `m = (n3+n6−1)/2 ≤ n`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5727-L5730
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5727-L5730

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.lin_m_le_n_of_case3 {n3 n5 n6 m : ℕ} (hm : n3 + n6 = 2 * m + 1) :
    m ≤ n3 + n5 + n6 := by sorry
