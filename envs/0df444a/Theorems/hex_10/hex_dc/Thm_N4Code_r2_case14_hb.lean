-- Prove2me | Theorems.hex_10.hex_dc.Thm_N4Code_r2_case14_hb
-- name    : N4Code.r2_case14_hb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:04.520833+00:00
-- url     : https://prove2.me/theorems/10dcdcae-f496-5a66-8b56-58e3acde4025
-- title:
--   N4 Code: r2 case14 hb
-- statement:
--   `thm:linearopt` (Theorem 2) case 1-4 (n = 3k−1): `b ≥ c+1`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7457-L7467
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7457-L7467

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r2_case14_hb {a b c : ℕ} (hcb : c ≤ b) (hpar4 : SameParity a b (c + 1)) :
    c + 1 ≤ b := by sorry
