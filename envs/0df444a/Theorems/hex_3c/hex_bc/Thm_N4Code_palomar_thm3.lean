-- Prove2me | Theorems.hex_3c.hex_bc.Thm_N4Code_palomar_thm3
-- name    : N4Code.palomar_thm3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:34.3704+00:00
-- url     : https://prove2.me/theorems/3cbcf992-c0ea-40e7-af3a-a31ba3ee6632
-- title:
--   N4 Code: palomar thm3
-- statement:
--   The N4 Code construction uses the palomar thm3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L56-L60
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/Solution.lean#L56-L60

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
set_option autoImplicit true

theorem N4Code.palomar_thm3 (n : ℕ) (hn : n > 3) (C : N4Code.Code n)
    (hnot : ∀ C' : N4Code.Code n, N4Code.Equivalent C C' →
      ¬ (N4Code.IsLinear C' ∨ N4Code.ClassI C' ∨ N4Code.ClassII C')) :
    ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C := by sorry
