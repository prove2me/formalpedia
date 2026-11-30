-- Prove2me | Theorems.hex_1d.hex_34.Thm_N4Code_n3_caseB_col4_reduce
-- name    : N4Code.n3_caseB_col4_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:42.733555+00:00
-- url     : https://prove2.me/theorems/1d34702d-f692-515e-a541-09b6dabe7e1e
-- title:
--   N4 Code: n3 case B col4 reduce
-- statement:
--   Case-B reduction for |4| > 0: swapping rows 1,3 maps type 4 to 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1250-L1286
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1250-L1286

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

theorem N4Code.n3_caseB_col4_reduce (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h4 : 0 < count C 4) (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h7 : count C 7 = 0) :
    ∃ Ct : Code 3, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin 3, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by sorry
