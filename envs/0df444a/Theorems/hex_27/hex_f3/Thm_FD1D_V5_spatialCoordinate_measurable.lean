-- Prove2me | Theorems.hex_27.hex_f3.Thm_FD1D_V5_spatialCoordinate_measurable
-- name    : FD1D.V5.spatialCoordinate_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:16.884054+00:00
-- url     : https://prove2.me/theorems/27f31cfd-0177-5013-ba20-ebc372149beb
-- title:
--   V5: spatial Coordinate measurable
-- statement:
--   The V5 construction uses the spatial Coordinate measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L90-L92
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L90-L92

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialCoordinate_measurable (j : Fin m) :
    Measurable (fun s : SpatialState m => (s j : ℝ)) := by sorry
