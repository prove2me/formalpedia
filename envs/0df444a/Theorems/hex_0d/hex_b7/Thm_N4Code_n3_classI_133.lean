-- Prove2me | Theorems.hex_0d.hex_b7.Thm_N4Code_n3_classI_133
-- name    : N4Code.n3_classI_133
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.083551+00:00
-- url     : https://prove2.me/theorems/0db70c4e-4ef8-4ace-b581-f3acf7830e79
-- title:
--   N4 Code: n3 class I 133
-- statement:
--   The N4 Code construction uses the n3 class I 133 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1627-L1633
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1627-L1633

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n3_classI_133 (C : Code 3) (h1 : count C 1 = 1) (h3 : count C 3 = 2)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) : ClassI C := by sorry
