-- Prove2me | Theorems.hex_13.hex_0a.Thm_N4Code_lin_lambda_diff_one_column
-- name    : N4Code.lin_lambda_diff_one_column
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:33.052679+00:00
-- url     : https://prove2.me/theorems/130af14c-f1fb-474b-a76d-89b973eca5c1
-- title:
--   N4 Code: lin lambda diff one column
-- statement:
--   Theorem `the:1` (Theorem 20) for the 3 → 5 change: exact λ-difference.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4784-L4809
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4784-L4809

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_lambda_diff_one_column {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      lambda C' ε - lambda C ε =
        ((1 - ε) ^ n / 4) * (1 - ε / (1 - ε)) *
          ∑ d ∈ Finset.Icc 1 n,
            ((linAlpha3 C t d : ℝ) - (linAlpha5 C t (d - 1) : ℝ)) *
              (ε / (1 - ε)) ^ (d - 1) := by sorry
