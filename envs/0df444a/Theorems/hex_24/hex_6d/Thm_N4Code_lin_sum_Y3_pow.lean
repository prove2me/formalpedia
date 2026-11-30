-- Prove2me | Theorems.hex_24.hex_6d.Thm_N4Code_lin_sum_Y3_pow
-- name    : N4Code.lin_sum_Y3_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:11.788441+00:00
-- url     : https://prove2.me/theorems/246d7378-f4c1-425e-80ac-bfe30e274ede
-- title:
--   N4 Code: lin sum Y3 pow
-- statement:
--   Σ over Y3 words of r^(d−1), grouped by distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4568-L4581
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4568-L4581

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_sum_Y3_pow {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (r : ℝ) :
    (∑ y ∈ Finset.univ.filter (linY3 C t), r ^ (dCode C y - 1)) =
      ∑ d ∈ Finset.Icc 1 n, (linAlpha3 C t d : ℝ) * r ^ (d - 1) := by sorry
