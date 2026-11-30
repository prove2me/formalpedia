-- Prove2me | Theorems.hex_38.hex_66.Thm_FD1D_V5_toConfiguration_countState
-- name    : FD1D.V5.toConfiguration_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:31:04.582204+00:00
-- url     : https://prove2.me/theorems/3866c80a-9579-48c7-a845-dfc375af60aa
-- title:
--   V5: to Configuration count State
-- statement:
--   The V5 construction uses the to Configuration count State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L52-L54
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L52-L54

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.toConfiguration_countState (L : ℕ) (s : SpatialState m) :
    (toConfiguration L s).countState = spatialCount L s := by sorry

attribute [defeq] FD1D.V5.toConfiguration_countState
