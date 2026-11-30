-- Prove2me | Theorems.hex_04.hex_35.Thm_N4Code_lin_Psi_real
-- name    : N4Code.lin_Psi_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:39.546645+00:00
-- url     : https://prove2.me/theorems/04352610-ca8d-4001-9c3a-002334c88ef6
-- title:
--   N4 Code: lin Psi real
-- statement:
--   The real prefix sums of α³(i) − α⁵(i−1) equal the integer Ψ_d.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4812-L4839
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4812-L4839

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_Psi_real {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) =
      linPsi C t d := by sorry
