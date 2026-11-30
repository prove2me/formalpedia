-- Prove2me | solution 1 for Complex.locallyIntegrableOn_indicator_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:52.929452+00:00
-- url     : https://prove2.me/submissions/d7cfa06a-b397-410b-b9f1-7a9775680498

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

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {a : ℝ} {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 a)) :
    LocallyIntegrableOn (Set.indicator (Ioc (0 : ℝ) a) K) (Ioi 0) := by
  have hint : IntegrableOn (Set.indicator (Ioc (0 : ℝ) a) K) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (hK.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact hint.locallyIntegrableOn
end Complex
