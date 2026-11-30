-- Prove2me | Theorems.hex_43.hex_03.Thm_CKLaneA3X_Step026_row19_slots6_7
-- name    : CKLaneA3X.Step026.row19_slots6_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T01:20:43.162466+00:00
-- url     : https://prove2.me/theorems/43037a6d-2e4e-4390-a3a3-17dd00d220d9
-- title:
--   A3X output row 19, slots 6 and 7 Laurent blocks
-- statement:
--   The complete Laurent lists at sparse-list slots 6 and 7 of product output row 19 agree with the exact stored D_mInner lists. The stored pair contains 22 Laurent monomials, with sigma exponents 6 and 7. Product sparse-key equality and other slots remain separate obligations.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA3X/Step026.lean#L15

import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_92.hex_5d.Def_A3X_Step026_data

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open CKLaneA3X

theorem CKLaneA3X.Step026.row19_slots6_7 (i : Fin 2) : (((TPoly.mulT D_m.P D_inner.P 24).getD 19 []).getD (6 + i.val) (0, [])).2 = ((D_mInner.P.getD 19 []).getD (6 + i.val) (0, [])).2 := by sorry
