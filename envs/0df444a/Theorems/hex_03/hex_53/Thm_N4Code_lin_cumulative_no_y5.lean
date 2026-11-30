-- Prove2me | Theorems.hex_03.hex_53.Thm_N4Code_lin_cumulative_no_y5
-- name    : N4Code.lin_cumulative_no_y5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:40.655642+00:00
-- url     : https://prove2.me/theorems/0353ed90-9962-4563-a338-3c7cd8e78217
-- title:
--   N4 Code: lin cumulative no y5
-- statement:
--   Corollary `cor:1` (Corollary 21) (3) for the 3 → 5 change: if Y5 = ∅ then λ_{C'} ≥ λ_C,
--   with equality iff Y3 = ∅.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1074-L1137
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1074-L1137

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_cumulative_no_y5 {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (h5 : ∀ y : Word n, ¬ linY5 C t y) :
    UniversalBetter C' C ∧
      (UniversalEqual C' C ↔ ∀ y : Word n, ¬ linY3 C t y) := by sorry
