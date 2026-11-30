-- Prove2me | Theorems.hex_1e.hex_77.Thm_FD1D_refreshAssignment_apply_of_lt
-- name    : FD1D.refreshAssignment_apply_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:32.124055+00:00
-- url     : https://prove2.me/theorems/1e776b06-be1a-4c71-b00f-c5441e813f2c
-- title:
--   FD1 D: refresh Assignment apply of lt
-- statement:
--   The FD1 D construction uses the refresh Assignment apply of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L43-L47
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L43-L47

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_apply_of_lt {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : j.val < k) :
    refreshAssignment initial replenishment k j = replenishment j := by sorry
