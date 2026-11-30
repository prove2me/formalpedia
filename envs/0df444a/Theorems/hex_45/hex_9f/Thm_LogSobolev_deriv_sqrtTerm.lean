-- Prove2me | Theorems.hex_45.hex_9f.Thm_LogSobolev_deriv_sqrtTerm
-- name    : LogSobolev.deriv_sqrtTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:57:05.365282+00:00
-- url     : https://prove2.me/theorems/459f44ac-83f8-5c85-ae8d-502ab61732ed
-- title:
--   Log Sobolev: deriv sqrt Term
-- statement:
--   First derivative of sqrtTerm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L406-L437
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L406-L437

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev

theorem LogSobolev.deriv_sqrtTerm {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv sqrtTerm t = 2 * t / sqrt (1 - t^2) := by sorry
