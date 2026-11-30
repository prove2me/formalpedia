-- Prove2me | Theorems.hex_2c.hex_08.Thm_FD1D_FiniteLaw_toMeasure_map
-- name    : FD1D.FiniteLaw.toMeasure_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:51.996546+00:00
-- url     : https://prove2.me/theorems/2c08de40-6ffd-477d-806d-967cf500df6d
-- title:
--   Finite Law: to Measure map
-- statement:
--   Converting a finite-law pushforward to a measure is ordinary measure pushforward.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L59-L77
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L59-L77

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem FD1D.FiniteLaw.toMeasure_map [DecidableEq β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : FiniteLaw α) (f : α → β) (hf : Measurable f) :
    Measure.map f μ.toMeasure = (μ.map f).toMeasure := by sorry
