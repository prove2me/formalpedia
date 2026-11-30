-- Prove2me | Theorems.hex_40.hex_82.Thm_FD1D_V5_ContinuousProcess_toMeasure_dirac
-- name    : FD1D.V5.ContinuousProcess.toMeasure_dirac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:59:29.982694+00:00
-- url     : https://prove2.me/theorems/4082c773-3571-5594-97e8-5b380b1562d5
-- title:
--   Continuous Process: to Measure dirac
-- statement:
--   A finite point law is represented by the corresponding measure-theoretic Dirac law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L327-L338
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L327-L338

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.toMeasure_dirac
    {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (x : α) :
    (FiniteLaw.dirac x).toMeasure = Measure.dirac x := by sorry
