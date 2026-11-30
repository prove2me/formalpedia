-- Prove2me | Theorems.hex_42.hex_88.Thm_N4Code_palomar_thm5
-- name    : N4Code.palomar_thm5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.163386+00:00
-- url     : https://prove2.me/theorems/42889b1b-8955-4cb7-8dec-04d475e3cd1c
-- title:
--   N4 Code: palomar thm5
-- statement:
--   The N4 Code construction uses the palomar thm5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L71-L78
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L71-L78

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm5 (n : ℕ) (hn2 : 2 ≤ n) (hn8 : n ≤ 8) :
    (n ≠ 3 → ∀ C : N4Code.Code n,
      (∀ C' : N4Code.Code n, N4Code.Equivalent C C' → ¬ N4Code.IsLinear C') →
        ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C) ∧
      (n = 3 → ∀ C : N4Code.Code 3,
        (∀ C' : N4Code.Code 3, N4Code.Equivalent C C' → ¬ N4Code.InOptimal3 C') →
          ∃ D : N4Code.Code 3, N4Code.UniversalStrictBetter D C) := by sorry
