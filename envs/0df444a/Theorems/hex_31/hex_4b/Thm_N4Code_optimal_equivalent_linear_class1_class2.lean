-- Prove2me | Theorems.hex_31.hex_4b.Thm_N4Code_optimal_equivalent_linear_class1_class2
-- name    : N4Code.optimal_equivalent_linear_class1_class2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:09.314271+00:00
-- url     : https://prove2.me/theorems/314b192e-0c88-4517-857b-e1053ff7b0c5
-- title:
--   N4 Code: optimal equivalent linear class1 class2
-- statement:
--   The N4 Code construction uses the optimal equivalent linear class1 class2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2179-L2189
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2179-L2189

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.optimal_equivalent_linear_class1_class2 (n : ℕ) (hn : n > 3) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ C : Code n,
      OptimalAt C ε →
        ∃ C' : Code n, Equivalent C C' ∧
          (IsLinear C' ∨ ClassI C' ∨ ClassII C') := by sorry
