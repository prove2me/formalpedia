-- Prove2me | Theorems.hex_47.hex_c6.Thm_N4Code_r1_base_cases
-- name    : N4Code.r1_base_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:58.515945+00:00
-- url     : https://prove2.me/theorems/47c633e3-559e-4f4a-9a5c-665ba84678a2
-- title:
--   N4 Code: r1 base cases
-- statement:
--   The sorted triples with sum 3k+1 (n = 3k+1 residue) and spread ≤ 3:
--   the two ideals (k+1,k,k), (k+2,k,k−1), plus (k+1,k+1,k−1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7641-L7676
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7641-L7676

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r1_base_cases {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + k) (hsp : A - C ≤ 3) :
    (A = k + 1 ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k + 1 ∧ C = k - 1) ∨
      (A = k + 2 ∧ B = k ∧ C = k - 1) := by sorry
