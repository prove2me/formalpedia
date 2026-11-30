-- Prove2me | Theorems.hex_07.hex_49.Thm_N4Code_linear_opt_residue0
-- name    : N4Code.linear_opt_residue0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:46:56.288084+00:00
-- url     : https://prove2.me/theorems/07492929-251d-4ca9-821b-d97acc791e25
-- title:
--   N4 Code: linear opt residue0
-- statement:
--   Theorem `thm:linearopt` (Theorem 2), n = 3k (k ≥ 2): C(k+1,k+1,k−2) and C(k+1,k,k−1)
--   strictly dominate every other non-equivalent linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10599-L10685
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10599-L10685

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_residue0 {k : ℕ} (hk : k ≥ 2) :
    (∀ D : Code (k + 1 + k + (k - 1)), IsLinear D →
        ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 1) (k + 1) (k - 2) (by omega)) D) ∧
      (∀ D : Code (k + 1 + k + (k - 1)), IsLinear D →
        ¬ Equivalent (linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ Equivalent (linCode (k + 1) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) D) := by sorry
