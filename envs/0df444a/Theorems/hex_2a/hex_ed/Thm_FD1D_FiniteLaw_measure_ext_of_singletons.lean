-- Prove2me | Theorems.hex_2a.hex_ed.Thm_FD1D_FiniteLaw_measure_ext_of_singletons
-- name    : FD1D.FiniteLaw.measure_ext_of_singletons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:11.701945+00:00
-- url     : https://prove2.me/theorems/2aedbf36-763d-55f9-83c4-8ac614134f97
-- title:
--   Finite Law: measure ext of singletons
-- statement:
--   Measures on a finite measurable-singleton space are determined by point masses.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L23-L27
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L23-L27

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

theorem FD1D.FiniteLaw.measure_ext_of_singletons [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α}
    (h : ∀ x, μ ({x} : Set α) = ν ({x} : Set α)) :
    μ = ν := by sorry
