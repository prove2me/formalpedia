-- Prove2me | Theorems.hex_04.hex_c6.Thm_N4Code_linear_zero_to_nozero
-- name    : N4Code.linear_zero_to_nozero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:50.244815+00:00
-- url     : https://prove2.me/theorems/04c6f6fb-3afc-51db-87ae-9d1ec81ef9f7
-- title:
--   N4 Code: linear zero to nozero
-- statement:
--   `thm:linearopt` (Theorem 2) zero-column engine: any linear code with at least one
--   zero column is weakly dominated by a linear code with no zero columns; in the
--   C0 case the replacement has all-odd counts (3,5,6), otherwise the domination
--   is strict.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9744-L9805
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9744-L9805

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_zero_to_nozero {n : ℕ} (D : Code n) (hlin : IsLinear D) (hz : count D 0 ≥ 1) :
    ∃ D' : Code n, IsLinear D' ∧ count D' 0 = 0 ∧ UniversalBetter D' D ∧
      (UniversalStrictBetter D' D ∨ (Odd (count D' 3) ∧ Odd (count D' 5) ∧ Odd (count D' 6))) := by sorry
