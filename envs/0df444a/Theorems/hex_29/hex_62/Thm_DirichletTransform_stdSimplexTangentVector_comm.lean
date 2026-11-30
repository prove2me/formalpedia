-- Prove2me | Theorems.hex_29.hex_62.Thm_DirichletTransform_stdSimplexTangentVector_comm
-- name    : DirichletTransform.stdSimplexTangentVector_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:19.314261+00:00
-- url     : https://prove2.me/theorems/296279b8-8f24-418f-bff6-165f0a1e82d4
-- title:
--   Dirichlet Transform: std Simplex Tangent Vector comm
-- statement:
--   Reversing a simplex tangent direction negates it.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L65-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L65-L67

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.stdSimplexTangentVector_comm (j k : ι) :
    stdSimplexTangentVector k j = -stdSimplexTangentVector j k := by sorry
