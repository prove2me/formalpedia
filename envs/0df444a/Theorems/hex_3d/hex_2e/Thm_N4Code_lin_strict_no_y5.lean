-- Prove2me | Theorems.hex_3d.hex_2e.Thm_N4Code_lin_strict_no_y5
-- name    : N4Code.lin_strict_no_y5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:41.802482+00:00
-- url     : https://prove2.me/theorems/3d2ed5df-c1b3-4bfa-bf4f-e8fe371244a0
-- title:
--   N4 Code: lin strict no y5
-- statement:
--   The strict version of `lin_cumulative_no_y5`: Y3 nonempty gives strictness.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3437-L3485
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3437-L3485

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_strict_no_y5 {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (h5 : ∀ y : Word n, ¬ linY5 C t y)
    (h3 : ∃ y : Word n, linY3 C t y) :
    UniversalStrictBetter C' C := by sorry
