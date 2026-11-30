-- Prove2me | Theorems.hex_19.hex_45.Thm_N4Code_lm_lift_equiv
-- name    : N4Code.lm_lift_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:05.826929+00:00
-- url     : https://prove2.me/theorems/19457009-038d-4f04-9ee7-e06d5e97a1a2
-- title:
--   N4 Code: lm lift equiv
-- statement:
--   Lift a `∃`-result for an equivalent code back to the original code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4619-L4623
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4619-L4623

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_lift_equiv {n : ℕ} {C Ct : Code n} (hEq : Equivalent C Ct)
    (hres : ∃ C'' : Code n, Equivalent Ct C'' ∧ (IsLinear C'' ∨ ClassI C'' ∨ ClassII C'' ∨ ClassIII C'')) :
    ∃ C' : Code n, Equivalent C C' ∧ (IsLinear C' ∨ ClassI C' ∨ ClassII C' ∨ ClassIII C') := by sorry
