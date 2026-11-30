-- Prove2me | Theorems.hex_1e.hex_7e.Thm_N4Code_linear_opt_residue1
-- name    : N4Code.linear_opt_residue1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:47:00.64909+00:00
-- url     : https://prove2.me/theorems/1e7efe35-b4ee-5a5f-999c-876415a03d75
-- title:
--   N4 Code: linear opt residue1
-- statement:
--   Theorem `thm:linearopt` (Theorem 2), n = 3k+1 (k ≥ 1): C(k+1,k,k) and C(k+2,k,k−1)
--   strictly dominate every other non-equivalent linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10689-L10775
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10689-L10775

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_opt_residue1 {k : ℕ} (hk : k ≥ 1) :
    (∀ D : Code (k + 1 + k + k), IsLinear D →
        ¬ Equivalent (linCode (k + 1) k k (by omega)) D →
        ¬ Equivalent (linCode (k + 2) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 1) k k (by omega)) D) ∧
      (∀ D : Code (k + 1 + k + k), IsLinear D →
        ¬ Equivalent (linCode (k + 1) k k (by omega)) D →
        ¬ Equivalent (linCode (k + 2) k (k - 1) (by omega)) D →
          UniversalStrictBetter (linCode (k + 2) k (k - 1) (by omega)) D) := by sorry
