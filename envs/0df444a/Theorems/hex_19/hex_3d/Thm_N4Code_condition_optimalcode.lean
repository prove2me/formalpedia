-- Prove2me | Theorems.hex_19.hex_3d.Thm_N4Code_condition_optimalcode
-- name    : N4Code.condition_optimalcode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:15.430132+00:00
-- url     : https://prove2.me/theorems/193d8535-cb76-42e1-9d25-cf11116426e6
-- title:
--   N4 Code: condition optimalcode
-- statement:
--   Per-ε corollary of Theorem `thm:condition_optimalcode` (Theorem 4): under the stated
--   Class-I condition, every code optimal at one fixed crossover probability is equivalent to
--   a linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2235-L2246
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2235-L2246

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.condition_optimalcode (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 →
      ∀ t : Fin n, C t = col1 →
        UniversalBetter (replaceColumn C t (argminType C)) C) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ C : Code n,
      OptimalAt C ε → ∃ C' : Code n, Equivalent C C' ∧ IsLinear C' := by sorry
