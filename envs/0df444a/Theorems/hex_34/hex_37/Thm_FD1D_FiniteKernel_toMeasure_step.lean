-- Prove2me | Theorems.hex_34.hex_37.Thm_FD1D_FiniteKernel_toMeasure_step
-- name    : FD1D.FiniteKernel.toMeasure_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:51:26.406799+00:00
-- url     : https://prove2.me/theorems/3437d33b-b3ac-5e6e-91aa-347fb6632421
-- title:
--   Finite Kernel: to Measure step
-- statement:
--   Mathlib kernel composition realizes the project's finite-law step.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L102-L126
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean#L102-L126

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]

theorem FD1D.FiniteKernel.toMeasure_step [MeasurableSpace α]
    [MeasurableSingletonClass α] (K : FiniteKernel α) (μ : FiniteLaw α) :
    K.toKernel ∘ₘ μ.toMeasure = (K.step μ).toMeasure := by sorry
