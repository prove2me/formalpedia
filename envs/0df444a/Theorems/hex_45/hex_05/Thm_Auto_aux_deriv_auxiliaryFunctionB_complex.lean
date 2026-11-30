-- Prove2me | Theorems.hex_45.hex_05.Thm_Auto_aux_deriv_auxiliaryFunctionB_complex
-- name    : Auto.aux_deriv_auxiliaryFunctionB_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:45:45.722463+00:00
-- url     : https://prove2.me/theorems/4505a298-01b1-5b83-a28b-635492c4cc6b
-- title:
--   Auto: aux deriv auxiliary Function B complex
-- statement:
--   This auxiliary identity gives the complex derivative of $B$ used in inverse-Fourier
--   integration by parts.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4805-L4808
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4805-L4808

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real RealInnerProductSpace Topology
noncomputable section

theorem Auto.aux_deriv_auxiliaryFunctionB_complex (x : ℝ) :
    deriv (fun y : ℝ => (auxiliaryFunctionB y : ℂ)) x =
      (auxiliaryFunctionBDerivative x : ℂ) := by sorry
