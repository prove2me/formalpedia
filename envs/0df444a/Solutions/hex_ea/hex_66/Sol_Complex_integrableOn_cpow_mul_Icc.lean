-- Prove2me | solution 1 for Complex.integrableOn_cpow_mul_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:26.033269+00:00
-- url     : https://prove2.me/submissions/9ab2e15a-78b7-4894-882e-97e91dd95de5

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Theorems.hex_44.hex_15.Thm_Complex_integrableOn_cpow_Icc

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 ≤ a)
    {K : ℝ → ℂ} (hK : ContinuousOn K (Icc 0 a)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * K t) (Icc 0 a) :=
  (integrableOn_cpow_Icc hα ha).mul_continuousOn hK isCompact_Icc
end Complex
