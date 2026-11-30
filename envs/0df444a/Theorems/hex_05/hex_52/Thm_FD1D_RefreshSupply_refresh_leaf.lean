-- Prove2me | Theorems.hex_05.hex_52.Thm_FD1D_RefreshSupply_refresh_leaf
-- name    : FD1D.RefreshSupply.refresh_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:24:09.584486+00:00
-- url     : https://prove2.me/theorems/0552ed13-aacd-5f7e-a586-8589c4a4db5c
-- title:
--   Refresh Supply: refresh leaf
-- statement:
--   The Refresh Supply construction uses the refresh leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L182-L186
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L182-L186

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply

theorem FD1D.RefreshSupply.refresh_leaf {L m : ℕ}
    (initial replenishment : RefreshSupply L m) (k : ℕ) :
    (initial.refresh replenishment k).leaf =
      refreshAssignment initial.leaf replenishment.leaf k := by sorry

attribute [defeq] FD1D.RefreshSupply.refresh_leaf
