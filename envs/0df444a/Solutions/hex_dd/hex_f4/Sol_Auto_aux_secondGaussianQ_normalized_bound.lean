-- Prove2me | solution 1 for Auto.aux_secondGaussianQ_normalized_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:30.826862+00:00
-- url     : https://prove2.me/submissions/e84f59bd-8dd7-453e-bb48-b1365fb60373

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_93.hex_74.Thm_Auto_aux_gaussianBumpEstimate_contDiff
public import Theorems.hex_70.hex_e2.Thm_Auto_aux_gaussianBumpEstimate_pointwise
public import Theorems.hex_1e.hex_8f.Thm_Auto_aux_secondGaussian_scaled_normalized_deriv_le
public import Theorems.hex_ba.hex_33.Thm_Auto_aux_secondGaussianQ_eq_gaussianBumpQuotients

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N l : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (hl : l ≤ N) (xi : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ ≤
      2 * c * C_gaussianBumpEstimate l := by
  let A : ℝ → ℂ := fun x => gaussianBumpQuotient (mu / lambda) phiHat (lambda * x)
  let B : ℝ → ℂ := gaussianBumpQuotient mu phiHat
  have hlambdaPos : 0 < lambda := hmu.trans_le hmulambda
  have hlambda0 : 0 ≤ lambda := hlambdaPos.le
  have hlambda1 : lambda ≤ 1 := by linarith
  have hmuDiv0 : 0 ≤ mu / lambda := div_nonneg hmu.le hlambda0
  have hmuDiv1 : mu / lambda ≤ 1 := by
    rw [div_le_iff₀ hlambdaPos]
    simpa using hmulambda
  have hphi_l : ContDiff ℝ l phiHat := hphi.of_le (by exact_mod_cast hl)
  have hphiBound_l : ∀ m : ℕ, m ≤ l → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c := by
    intro m hm xi
    exact hphiBound m (hm.trans hl) xi
  have hAcont : ContDiff ℝ l A := by
    dsimp [A]
    have hlin : ContDiff ℝ l (fun x : ℝ => lambda * x) := by fun_prop
    exact (aux_gaussianBumpEstimate_contDiff l (mu / lambda) phiHat hphi_l).comp hlin
  have hBcont : ContDiff ℝ l B := by
    exact aux_gaussianBumpEstimate_contDiff l mu phiHat hphi_l
  have hApoint : ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l A xi‖ ≤
      c * C_gaussianBumpEstimate l := by
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l A xi‖ ≤
          ((2 * Real.pi)⁻¹ : ℝ) ^ l *
            ‖iteratedDeriv l (gaussianBumpQuotient (mu / lambda) phiHat) (lambda * xi)‖ := by
          simpa only [A] using aux_secondGaussian_scaled_normalized_deriv_le l lambda
            (gaussianBumpQuotient (mu / lambda) phiHat) xi hlambda0 hlambda1
            (aux_gaussianBumpEstimate_contDiff l (mu / lambda) phiHat hphi_l)
      _ ≤ c * C_gaussianBumpEstimate l :=
        aux_gaussianBumpEstimate_pointwise l c (mu / lambda) phiHat hc hmuDiv0 hmuDiv1
          hphi_l hsupp hphiBound_l (lambda * xi)
  have hBpoint : ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l B xi‖ ≤
      c * C_gaussianBumpEstimate l := by
    exact aux_gaussianBumpEstimate_pointwise l c mu phiHat hc hmu.le
      (hmulambda.trans hlambda1) hphi_l hsupp hphiBound_l xi
  have hQeq : aux_secondGaussianQ phiHat mu lambda = A - B := by
    simpa only [A, B] using
      aux_secondGaussianQ_eq_gaussianBumpQuotients phiHat mu lambda hlambdaPos.ne'
  rw [hQeq, iteratedDeriv_sub hAcont.contDiffAt hBcont.contDiffAt]
  have hq : 0 ≤ ((2 * Real.pi)⁻¹ : ℝ) ^ l := by positivity
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l A xi - iteratedDeriv l B xi‖ ≤
        ((2 * Real.pi)⁻¹ : ℝ) ^ l *
          (‖iteratedDeriv l A xi‖ + ‖iteratedDeriv l B xi‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hq
    _ = ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l A xi‖ +
        ((2 * Real.pi)⁻¹ : ℝ) ^ l * ‖iteratedDeriv l B xi‖ := by ring
    _ ≤ c * C_gaussianBumpEstimate l + c * C_gaussianBumpEstimate l :=
      add_le_add hApoint hBpoint
    _ = 2 * c * C_gaussianBumpEstimate l := by ring
end Auto
