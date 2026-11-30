-- Prove2me | Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1
-- name    : N4Code.dPp_eq_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:05.951857+00:00
-- url     : https://prove2.me/theorems/130b6681-bd97-58be-9365-5c720f2c04a2
-- title:
--   N4 Code: d Pp eq col1
-- statement:
--   d_P(F_t y) = d_P(y) ∓ 1 for a type-1 changed column: the two branches of
--   paper Example 7 (s=1→s'=3), eq. (86) (d'_P = d_3 − y_1 + \bar y_1, i.e. d'₁ =
--   d_3 − 1 when y_t = 1 and d_3 + 1 when y_t = 0).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L178-L191
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L178-L191

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dPp_eq_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    (y t = true → dPp C t y = dP C y - 1) ∧
      (y t = false → dPp C t y = dP C y + 1) := by sorry
