-- Prove2me | Theorems.hex_05.hex_a3.Thm_FD1D_initializationMatchingCost_le_card
-- name    : FD1D.initializationMatchingCost_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:16.563179+00:00
-- url     : https://prove2.me/theorems/05a37485-24dd-4757-ba50-e746c2ccc805
-- title:
--   FD1 D: initialization Matching Cost le card
-- statement:
--   The complete `m`-step initialization period costs at most `m`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L302-L315
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L302-L315

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.initializationMatchingCost_le_card {L m : ℕ}
    (initial : RefreshSupply L m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    initializationMatchingCost initial demand ≤ (m : ℝ) := by sorry
