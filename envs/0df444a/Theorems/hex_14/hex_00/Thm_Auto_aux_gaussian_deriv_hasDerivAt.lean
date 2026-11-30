-- Prove2me | Theorems.hex_14.hex_00.Thm_Auto_aux_gaussian_deriv_hasDerivAt
-- name    : Auto.aux_gaussian_deriv_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:49:53.452866+00:00
-- url     : https://prove2.me/theorems/1400a05d-c95a-4dd4-9f17-38fa81e9664e
-- title:
--   Auto: aux gaussian deriv has Deriv At
-- statement:
--   This auxiliary second-derivative formula is used to differentiate the Gaussian quotient
--   in the off-origin expression for $B''$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4035-L4052
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L4035-L4052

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

theorem Auto.aux_gaussian_deriv_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => -2 * Real.pi * y * gaussian y)
      ((4 * Real.pi ^ 2 * x ^ 2 - 2 * Real.pi) * gaussian x) x := by sorry
