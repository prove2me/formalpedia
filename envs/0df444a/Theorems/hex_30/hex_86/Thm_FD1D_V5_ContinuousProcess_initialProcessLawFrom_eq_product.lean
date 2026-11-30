-- Prove2me | Theorems.hex_30.hex_86.Thm_FD1D_V5_ContinuousProcess_initialProcessLawFrom_eq_product
-- name    : FD1D.V5.ContinuousProcess.initialProcessLawFrom_eq_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:30:23.188801+00:00
-- url     : https://prove2.me/theorems/3086ffa9-56b3-594e-b30e-c4cc2152f9cd
-- title:
--   Continuous Process: initial Process Law From eq product
-- statement:
--   The Continuous Process construction uses the initial Process Law From eq product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L94-L97
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L94-L97

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.initialProcessLawFrom_eq_product
    (μ₀ : Measure (SpatialState m)) :
    initialProcessLawFrom μ₀ = μ₀.prod noiseLaw := by sorry

attribute [defeq] FD1D.V5.ContinuousProcess.initialProcessLawFrom_eq_product
