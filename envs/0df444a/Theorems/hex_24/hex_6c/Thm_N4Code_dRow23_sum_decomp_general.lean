-- Prove2me | Theorems.hex_24.hex_6c.Thm_N4Code_dRow23_sum_decomp_general
-- name    : N4Code.dRow23_sum_decomp_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:09.839341+00:00
-- url     : https://prove2.me/theorems/246cb120-1a85-5511-9f5b-0c3fb3d392f6
-- title:
--   N4 Code: d Row23 sum decomp general
-- statement:
--   d_i + d_j = w(c_i⊕c_j) + 2·K for any two rows i,j.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L305-L330
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L305-L330

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow23_sum_decomp_general {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    ∃ K : ℕ, dRow C i y + dRow C j y =
      hammingDist (row C i) (row C j) + 2 * K := by sorry
