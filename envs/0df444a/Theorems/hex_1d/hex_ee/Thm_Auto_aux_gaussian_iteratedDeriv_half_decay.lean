-- Prove2me | Theorems.hex_1d.hex_ee.Thm_Auto_aux_gaussian_iteratedDeriv_half_decay
-- name    : Auto.aux_gaussian_iteratedDeriv_half_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:47:09.849802+00:00
-- url     : https://prove2.me/theorems/1deeeb83-3ca4-44b4-a552-dc951ea73da5
-- title:
--   Auto: aux gaussian iterated Deriv half decay
-- statement:
--   This auxiliary sums the parity-compatible Hermite terms to give the order-dependent
--   half-Gaussian derivative estimate used in `gaussianBumpDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L679-L784
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/Gaussians.lean#L679-L784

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

theorem Auto.aux_gaussian_iteratedDeriv_half_decay (m : ℕ) (x : ℝ) :
    |iteratedDeriv m gaussian x| ≤
      (38 * ((m + 1 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) *
        Real.exp (-(Real.pi / 2) * x ^ 2) := by sorry
