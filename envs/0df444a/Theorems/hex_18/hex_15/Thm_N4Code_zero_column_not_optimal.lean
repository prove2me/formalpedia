-- Prove2me | Theorems.hex_18.hex_15.Thm_N4Code_zero_column_not_optimal
-- name    : N4Code.zero_column_not_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:45.737568+00:00
-- url     : https://prove2.me/theorems/18152483-b90d-5524-ac1e-e5ca54759141
-- title:
--   N4 Code: zero column not optimal
-- statement:
--   The N4 Code construction uses the zero column not optimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L999-L1100
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L999-L1100

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.zero_column_not_optimal {n : ℕ} (hn : 3 < n) {C : Code n}
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False)
    (t : Fin n) (ht : C t = col0) : False := by sorry
