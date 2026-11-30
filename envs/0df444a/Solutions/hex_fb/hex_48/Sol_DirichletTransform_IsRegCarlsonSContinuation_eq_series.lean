-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonSContinuation.eq_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:31:11.283803+00:00
-- url     : https://prove2.me/submissions/fd17797d-d7dc-4b27-9092-b0df394797a8

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_02.hex_6f.Thm_DirichletTransform_IsRegCarlsonSContinuation_eq
public import Theorems.hex_2d.hex_6c.Thm_DirichletTransform_isRegCarlsonSContinuation_series
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonSContinuation
theorem _root_.solution {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonSContinuation z G) : G = regCarlsonSSeries z :=
  hG.eq (isRegCarlsonSContinuation_series z)
end IsRegCarlsonSContinuation
end DirichletTransform
