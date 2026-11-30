-- Prove2me | Theorems.hex_15.hex_4c.Thm_N4Code_same_parity_5p_6p2_3m2_of
-- name    : N4Code.same_parity_5p_6p2_3m2_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:12.655528+00:00
-- url     : https://prove2.me/theorems/154ca3d4-2162-5ed5-ab1b-40e152c0322f
-- title:
--   N4 Code: same parity 5p 6p2 3m2 of
-- statement:
--   From `n3 ≡ n5+1 ≡ n6` derive `n5+1 ≡ n6+2 ≡ n3−2` (case 1, step 3).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6044-L6072
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6044-L6072

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.same_parity_5p_6p2_3m2_of {n3 n5 n6 : ℕ} (hn3 : 2 ≤ n3)
    (h : SameParity n3 (n5 + 1) n6) :
    SameParity (n5 + 1) (n6 + 2) (n3 - 2) := by sorry
