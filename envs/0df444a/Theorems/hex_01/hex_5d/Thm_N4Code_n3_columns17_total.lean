-- Prove2me | Theorems.hex_01.hex_5d.Thm_N4Code_n3_columns17_total
-- name    : N4Code.n3_columns17_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:37:24.810779+00:00
-- url     : https://prove2.me/theorems/015df688-6dcd-45a9-bf22-f5a13bcdad75
-- title:
--   N4 Code: n3 columns17 total
-- statement:
--   The 3 columns of a {1..7}-code sum to 3 over types 1..7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1148-L1160
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1148-L1160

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

theorem N4Code.n3_columns17_total (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    totalCounts C ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) = 3 := by sorry
