-- Prove2me | Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans
-- name    : N4Code.universalEqual_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:13.090042+00:00
-- url     : https://prove2.me/theorems/19a277af-db8f-470a-bea4-9522f0a9b746
-- title:
--   N4 Code: universal Equal trans
-- statement:
--   `UniversalEqual` is transitive.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5988-L5991
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5988-L5991

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_trans {n : ℕ} {C₁ C₂ C₃ : Code n} (h12 : UniversalEqual C₁ C₂)
    (h23 : UniversalEqual C₂ C₃) : UniversalEqual C₁ C₃ := by sorry
