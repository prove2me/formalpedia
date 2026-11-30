-- Prove2me | Theorems.hex_2d.hex_6c.Thm_DirichletTransform_isRegCarlsonSContinuation_series
-- name    : DirichletTransform.isRegCarlsonSContinuation_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:35.841945+00:00
-- url     : https://prove2.me/theorems/2d6c6a46-9ff9-4c47-87bb-ace1136cafbf
-- title:
--   Dirichlet Transform: is Reg Carlson SContinuation series
-- statement:
--   The exponential series realizes Carlson's entire regularized continuation of `S`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L214-L218
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L214-L218

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonSContinuation_series (z : ι → ℂ) :
    IsRegCarlsonSContinuation z (regCarlsonSSeries z) := by sorry
