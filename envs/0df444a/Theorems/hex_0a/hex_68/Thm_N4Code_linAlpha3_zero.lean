-- Prove2me | Theorems.hex_0a.hex_68.Thm_N4Code_linAlpha3_zero
-- name    : N4Code.linAlpha3_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:08.489163+00:00
-- url     : https://prove2.me/theorems/0a68d652-0942-418f-bf88-1b7b9aec4588
-- title:
--   N4 Code: lin Alpha3 zero
-- statement:
--   α³(0) = 0 for the linear change.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4545-L4553
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4545-L4553

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha3_zero {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    linAlpha3 C t 0 = 0 := by sorry
