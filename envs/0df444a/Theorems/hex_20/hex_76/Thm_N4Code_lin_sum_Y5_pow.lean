-- Prove2me | Theorems.hex_20.hex_76.Thm_N4Code_lin_sum_Y5_pow
-- name    : N4Code.lin_sum_Y5_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:12.458946+00:00
-- url     : https://prove2.me/theorems/2076f8ad-3271-413d-9c21-7005702272e5
-- title:
--   N4 Code: lin sum Y5 pow
-- statement:
--   Σ over Y5 words of r^d, grouped by distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4584-L4623
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4584-L4623

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_sum_Y5_pow {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (r : ℝ) :
    (∑ y ∈ Finset.univ.filter (linY5 C t), r ^ (dCode C y)) =
      ∑ d ∈ Finset.Icc 1 n, (linAlpha5 C t (d - 1) : ℝ) * r ^ (d - 1) := by sorry
