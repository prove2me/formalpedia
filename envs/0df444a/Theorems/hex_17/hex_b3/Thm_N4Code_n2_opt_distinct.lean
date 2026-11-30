-- Prove2me | Theorems.hex_17.hex_b3.Thm_N4Code_n2_opt_distinct
-- name    : N4Code.n2_opt_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:50.059835+00:00
-- url     : https://prove2.me/theorems/17b3064b-9b62-57c1-9f80-15974513f8c0
-- title:
--   N4 Code: n2 opt distinct
-- statement:
--   A universally-optimal `(2,4)` code has distinct rows: with a repeated row
--   some word is missing, and the full space is strictly better, contradicting
--   optimality.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L114-L157
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L114-L157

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

theorem N4Code.n2_opt_distinct {C : Code 2} (hopt : ∀ D : Code 2, UniversalBetter C D) :
    DistinctRows C := by sorry
