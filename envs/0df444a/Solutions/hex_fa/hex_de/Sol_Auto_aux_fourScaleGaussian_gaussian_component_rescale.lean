-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_gaussian_component_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:39.785138+00:00
-- url     : https://prove2.me/submissions/879e872b-f004-4fc5-ad70-3d0eaa25a71e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_94.hex_6d.Thm_Auto_aux_gaussianEstimate_coeff_nonneg
public import Theorems.hex_93.hex_74.Thm_Auto_aux_gaussianBumpEstimate_contDiff
public import Theorems.hex_70.hex_e2.Thm_Auto_aux_gaussianBumpEstimate_pointwise
public import Theorems.hex_9d.hex_01.Thm_Auto_aux_fourScaleGaussian_rescaledSmoothDecay2

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phiHat : ℝ → ℂ) (hc : 0 < c) (beta a : ℝ) (hbeta : 0 ≤ beta)
    (hbetaOne : beta ≤ 1) (ha : 0 < a) (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    MemW0 (FourierTransformInv.fourierInv
      (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) x‖ ≤
        c * (2 * C_smoothDecay2 N *
          max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N)) *
          scaledBracketBump N a x := by
  let Q : ℝ → ℂ := gaussianBumpQuotient beta phiHat
  have hQsupp : tsupport Q ⊆ Set.Icc (-1 : ℝ) 1 := by
    change tsupport (fun xi : ℝ =>
      (((Auto.gaussian (beta * xi))⁻¹ : ℝ) : ℂ) * phiHat xi) ⊆ Set.Icc (-1 : ℝ) 1
    exact tsupport_mul_subset_right.trans hsupp
  have hGaussianEstimateNonneg (k : ℕ) : 0 ≤ C_gaussianEstimate k := by
    unfold C_gaussianEstimate
    apply mul_nonneg (Real.exp_pos _).le
    apply Finset.sum_nonneg
    intro l _
    exact aux_gaussianEstimate_coeff_nonneg k l
  have hGaussianBumpEstimateNonneg (k : ℕ) : 0 ≤ C_gaussianBumpEstimate k := by
    unfold C_gaussianBumpEstimate
    apply mul_nonneg (Real.rpow_nonneg (by positivity) _)
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (by positivity) (hGaussianEstimateNonneg l)
  have hA : 0 ≤ c * C_gaussianBumpEstimate 0 :=
    mul_nonneg hc.le (hGaussianBumpEstimateNonneg 0)
  have hB : 0 ≤ c * C_gaussianBumpEstimate N :=
    mul_nonneg hc.le (hGaussianBumpEstimateNonneg N)
  have hphi0 : ContDiff ℝ 0 phiHat := hphi.of_le zero_le
  have hphiBound0 : ∀ m : ℕ, m ≤ 0 → ∀ xi : ℝ,
      ‖iteratedDeriv m phiHat xi‖ ≤ c := fun m hm xi =>
    hphiBound m (hm.trans (Nat.zero_le _)) xi
  have hzero : ∀ xi : ℝ, ‖Q xi‖ ≤ c * C_gaussianBumpEstimate 0 := by
    intro xi
    simpa only [Q, pow_zero, one_mul, iteratedDeriv_zero] using
      aux_gaussianBumpEstimate_pointwise 0 c beta phiHat hc.le hbeta hbetaOne hphi0 hsupp
        hphiBound0 xi
  have hNth : ∀ xi : ℝ, ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      ‖iteratedDeriv N Q xi‖ ≤ c * C_gaussianBumpEstimate N := by
    intro xi
    simpa only [Q] using
      aux_gaussianBumpEstimate_pointwise N c beta phiHat hc.le hbeta hbetaOne hphi hsupp
        hphiBound xi
  obtain ⟨hmem, hbound⟩ := aux_fourScaleGaussian_rescaledSmoothDecay2 N hN Q
    (aux_gaussianBumpEstimate_contDiff N beta phiHat hphi) hQsupp
    (c * C_gaussianBumpEstimate 0) (c * C_gaussianBumpEstimate N) a hA hB hzero hNth ha
  refine ⟨?_, ?_⟩
  · simpa only [Q] using hmem
  · intro x
    have hx := hbound x
    change ‖FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) x‖ ≤ _
    calc
      ‖FourierTransformInv.fourierInv (fun xi : ℝ => Q (a * xi)) x‖ ≤
          2 * C_smoothDecay2 N *
            max (c * C_gaussianBumpEstimate 0) (c * C_gaussianBumpEstimate N) *
              scaledBracketBump N a x := hx
      _ = c * (2 * C_smoothDecay2 N *
          max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N)) *
          scaledBracketBump N a x := by
        rw [← mul_max_of_nonneg (C_gaussianBumpEstimate 0)
          (C_gaussianBumpEstimate N) hc.le]
        ring
end Auto
