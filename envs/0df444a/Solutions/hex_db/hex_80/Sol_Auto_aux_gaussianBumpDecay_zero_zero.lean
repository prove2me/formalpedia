-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecay_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:08:28.324885+00:00
-- url     : https://prove2.me/submissions/81d9f515-d9f3-45df-81f6-dbce1db1ce4c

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
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_e4.hex_84.Thm_Auto_aux_gaussian_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real RealInnerProductSpace Topology
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |gaussian x| ≤ C_gaussianBumpDecay 0 0 * bracketBump x ^ 0 := by
  rw [abs_of_pos (aux_gaussian_pos x)]
  simp only [pow_zero, mul_one, C_gaussianBumpDecay]
  norm_num [Real.rpow_zero]
  exact aux_gaussian_le_one x
end Auto
