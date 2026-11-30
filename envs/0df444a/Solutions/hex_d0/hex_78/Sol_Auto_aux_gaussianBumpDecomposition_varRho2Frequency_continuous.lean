-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_varRho2Frequency_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:32:58.266737+00:00
-- url     : https://prove2.me/submissions/bf6dd0b9-0e57-4eba-b001-5cf6a8816ce6

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5e.hex_a1.Thm_Auto_aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
public import Theorems.hex_d7.hex_6b.Thm_Auto_aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt
public import Theorems.hex_16.hex_ea.Thm_Auto_aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    (hphi : Continuous phiHat)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus) :
    Continuous
      (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by
  have hmu : 2 * muMinus ≤ muPlus := hscales.1.trans (hscales.2.1.trans hscales.2.2)
  have hmuplus : muMinus < muPlus := by linarith
  have hrad : 0 < muPlus ^ 2 - muMinus ^ 2 := by nlinarith
  have ht : 0 < Real.sqrt (muPlus ^ 2 - muMinus ^ 2) := Real.sqrt_pos.2 hrad
  rw [continuous_iff_continuousAt]
  intro xi
  by_cases hxi : xi = 0
  · subst xi
    have hzero := aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
      phiHat hplateau lambdaMinus lambdaPlus
    have hfreq :
        fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu
          =ᶠ[nhds 0] fun _ : ℝ => 0 := by
      filter_upwards [hzero] with y hy
      simp [fourScaleGaussianVarRho2Frequency, hy]
    exact continuousAt_const.congr_of_eventuallyEq hfreq
  · have hD : ContinuousAt
        (fun y : ℝ => phiHat (lambdaMinus * y) - phiHat (lambdaPlus * y)) xi :=
      ((hphi.comp (by fun_prop)).sub (hphi.comp (by fun_prop))).continuousAt
    have hinv : ContinuousAt (fun y : ℝ =>
        (Auto.gaussian (muMinus * Real.sqrt |nu| * y) : ℂ)⁻¹) xi :=
      (aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
        (muMinus * Real.sqrt |nu|)).continuousAt
    have hreal :=
      aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt ht hxi (nu := nu)
    have hS : ContinuousAt
        (fun y : ℝ =>
          (((1 - Auto.gaussian
            (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * y)) ^ nu - 1 : ℝ) : ℂ)) xi := by
      have hsub : ContinuousAt (fun y : ℝ =>
          (1 - Auto.gaussian
            (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * y)) ^ nu - 1) xi :=
        hreal.sub continuousAt_const
      simpa only [Function.comp_def] using Complex.continuous_ofReal.continuousAt.comp
        (f := fun y : ℝ =>
          (1 - Auto.gaussian
            (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * y)) ^ nu - 1) hsub
    change ContinuousAt (fun y : ℝ =>
      (Auto.gaussian (muMinus * Real.sqrt |nu| * y) : ℂ)⁻¹ *
        (phiHat (lambdaMinus * y) - phiHat (lambdaPlus * y)) *
        (((1 - Auto.gaussian
          (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * y)) ^ nu - 1 : ℝ) : ℂ)) xi
    exact (hinv.mul hD).mul hS
end Auto
