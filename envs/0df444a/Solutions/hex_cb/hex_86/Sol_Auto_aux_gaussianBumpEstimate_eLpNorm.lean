-- Prove2me | solution 1 for Auto.aux_gaussianBumpEstimate_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:51.547004+00:00
-- url     : https://prove2.me/submissions/096315b7-319d-4acc-9196-e75004cdb059

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_70.hex_e2.Thm_Auto_aux_gaussianBumpEstimate_pointwise

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c mu : ℝ) (phiHat : ℝ → ℂ)
    (hc : 0 ≤ c) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    eLpNorm (fun xi : ℝ => ((2 * Real.pi)⁻¹ : ℝ) ^ N •
      iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi) ⊤ volume ≤
      ENNReal.ofReal (c * C_gaussianBumpEstimate N) := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [] with xi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)]
  exact aux_gaussianBumpEstimate_pointwise N c mu phiHat hc hmu0 hmu1 hphi hsupp
    hphiBound xi
end Auto
