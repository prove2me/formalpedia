-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_complexRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:58.330342+00:00
-- url     : https://prove2.me/submissions/52ee5eed-4014-4ee5-97f4-020926a415d5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_6b.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussianKernel_integrable
public import Theorems.hex_80.hex_7c.Thm_Auto_aux_diagonalSquareRoot_frequency_factor
public import Theorems.hex_64.hex_8d.Thm_Auto_aux_diagonalSquareRoot_inverseGaussian_scaled
public import Theorems.hex_90.hex_a3.Thm_Auto_aux_diagonalSquareRoot_inverseRho_scaled
public import Theorems.hex_7e.hex_92.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_sub
public import Theorems.hex_a7.hex_8c.Thm_Auto_aux_gaussianRescale_memW0
public import Theorems.hex_e9.hex_8a.Thm_Auto_aux_gaussian_integrable
public import Theorems.hex_e4.hex_84.Thm_Auto_aux_gaussian_le_one
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_f1.hex_13.Thm_Auto_aux_norm_le_wienerEnvelope
public import Theorems.hex_b8.hex_98.Thm_Auto_aux_one_sub_sqrtOneMinusGaussian_le_gaussian
public import Theorems.hex_3d.hex_12.Thm_Auto_aux_one_sub_sqrtOneMinusGaussian_nonneg
public import Theorems.hex_b2.hex_69.Thm_Auto_aux_sqrtGaussianFrequencyProfile_integrable
public import Theorems.hex_64.hex_98.Thm_Auto_aux_sqrtGaussianKernel_continuous
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_c5.hex_24.Thm_Auto_continuous_sqrtOneMinusGaussian
public import Theorems.hex_fb.hex_cc.Thm_Auto_gaussianRescale_fourier


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    let σ : ℝ := t₀ * (Real.sqrt 2)⁻¹
    let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
    FourierTransformInv.fourierInv
        (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) =
      (fun x : ℝ => (gaussianRescale σ x : ℂ)) -
        ((fun x : ℝ => (gaussianRescale σ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          fun x : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x)) := by
  dsimp
  let σ : ℝ := t₀ * (Real.sqrt 2)⁻¹
  let r : ℝ := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
  have ht₀ : 0 < t₀ := by linarith
  have ht₁ : 0 < t₁ := by linarith
  have hrad : 0 ≤ t₁ ^ 2 - t₀ ^ 2 := by
    nlinarith [sq_nonneg (t₁ - t₀), mul_nonneg (show 0 ≤ t₁ + t₀ by linarith)
      (show 0 ≤ t₁ - t₀ by linarith)]
  have hrsq : r ^ 2 = t₁ ^ 2 - t₀ ^ 2 := by
    dsimp [r]
    exact Real.sq_sqrt hrad
  have hr : 0 < r := by
    dsimp [r]
    rw [Real.sqrt_pos]
    nlinarith
  have hσ : 0 < σ := by
    dsimp [σ]
    positivity
  let G : ℝ → ℂ := fun x => (gaussianRescale σ x : ℂ)
  let R : ℝ → ℂ := fun x => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x)
  let ghat : ℝ → ℂ := fun ξ => (Auto.gaussian (σ * ξ) : ℂ)
  let rhohat : ℝ → ℂ := fun ξ => aux_sqrtGaussianFrequencyProfile (r * ξ)
  have hGint : Integrable G := by
    have hmem := aux_gaussianRescale_memW0 hσ
    have hreal : Integrable (gaussianRescale σ) := by
      refine hmem.2.mono hmem.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (Auto.aux_wienerEnvelope_nonneg hmem.1 zero_le_one x)] using
        Auto.aux_norm_le_wienerEnvelope hmem.1 zero_le_one x
    change Integrable (fun x : ℝ => (gaussianRescale σ x : ℂ))
    exact hreal.ofReal
  have hGcont : Continuous G := by
    change Continuous (fun x : ℝ => (gaussianRescale σ x : ℂ))
    exact Complex.continuous_ofReal.comp (aux_gaussianRescale_memW0 hσ).1
  have hRint : Integrable R := by
    have hcomp : Integrable (fun x : ℝ => aux_sqrtGaussianKernel (r⁻¹ * x)) :=
      aux_diagonalSquareRoot_sqrtGaussianKernel_integrable.comp_mul_left'
        (inv_ne_zero hr.ne')
    change Integrable (fun x : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x))
    convert hcomp.smul (r⁻¹ : ℝ) using 1
    ext x
    simp
  have hRcont : Continuous R := by
    have hcomp : Continuous (fun x : ℝ => aux_sqrtGaussianKernel (r⁻¹ * x)) :=
      aux_sqrtGaussianKernel_continuous.comp (continuous_const.mul continuous_id)
    change Continuous (fun x : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * x))
    exact (show Continuous (fun _ : ℝ => (r⁻¹ : ℝ)) from continuous_const).smul hcomp
  have hghat_int : Integrable ghat := by
    have hbase : Integrable (fun ξ : ℝ => (Auto.gaussian ξ : ℂ)) :=
      aux_gaussian_integrable.ofReal
    change Integrable (fun ξ : ℝ => (Auto.gaussian (σ * ξ) : ℂ))
    exact hbase.comp_mul_left' hσ.ne'
  have hrhohat_int : Integrable rhohat := by
    simpa [rhohat] using
      (aux_sqrtGaussianFrequencyProfile_integrable.comp_mul_left' hr.ne')
  have hrhohat_cont : Continuous rhohat := by
    dsimp only [rhohat, aux_sqrtGaussianFrequencyProfile]
    exact Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_sqrtOneMinusGaussian).comp
        (continuous_const.mul continuous_id))
  have hRinv : FourierTransformInv.fourierInv rhohat = R := by
    funext x
    dsimp [rhohat, R]
    exact aux_diagonalSquareRoot_inverseRho_scaled r x hr
  have hFR : FourierTransform.fourier R = rhohat := by
    have heven : ∀ ξ : ℝ, rhohat (-ξ) = rhohat ξ := by
      intro ξ
      dsimp only [rhohat, aux_sqrtGaussianFrequencyProfile]
      simp [sqrtOneMinusGaussian, Auto.gaussian]
    have hinv_eq_fourier : FourierTransformInv.fourierInv rhohat =
        FourierTransform.fourier rhohat := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      congr with ξ
      exact heven ξ
    have hFourierInt : Integrable (FourierTransform.fourier rhohat) := by
      rw [← hinv_eq_fourier, hRinv]
      exact hRint
    rw [← hRinv]
    exact hrhohat_cont.fourier_fourierInv_eq hrhohat_int hFourierInt
  have hFG : FourierTransform.fourier G = ghat := by
    simpa [G, ghat] using gaussianRescale_fourier σ hσ
  have hprod_int : Integrable (fun ξ : ℝ => ghat ξ * rhohat ξ) := by
    refine hghat_int.norm.mono' (hghat_int.aestronglyMeasurable.mul
      hrhohat_int.aestronglyMeasurable) ?_
    filter_upwards [] with ξ
    have hnon : 0 ≤ 1 - sqrtOneMinusGaussian (r * ξ) :=
      aux_one_sub_sqrtOneMinusGaussian_nonneg _
    have hle : 1 - sqrtOneMinusGaussian (r * ξ) ≤ 1 :=
      le_trans (aux_one_sub_sqrtOneMinusGaussian_le_gaussian _)
        (aux_gaussian_le_one _)
    have hnorm : ‖rhohat ξ‖ ≤ 1 := by
      dsimp only [rhohat, aux_sqrtGaussianFrequencyProfile]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
      exact hle
    calc
      ‖ghat ξ * rhohat ξ‖ = ‖ghat ξ‖ * ‖rhohat ξ‖ := norm_mul _ _
      _ ≤ ‖ghat ξ‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ‖ghat ξ‖ := by ring
  have hGbounded : BddAbove (Set.range fun x => ‖G x‖) := by
    refine ⟨σ⁻¹, ?_⟩
    rintro _ ⟨x, rfl⟩
    change ‖(gaussianRescale σ x : ℂ)‖ ≤ σ⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, gaussianRescale,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le),
      abs_of_nonneg (aux_gaussian_pos _).le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hσ.le) (aux_gaussian_le_one _)
  have hconv_cont : Continuous (G ⋆[ContinuousLinearMap.mul ℂ ℂ] R) := by
    exact BddAbove.continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) hGbounded hGcont hRint
  have hconv_int : Integrable (G ⋆[ContinuousLinearMap.mul ℂ ℂ] R) :=
    hGint.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hRint
  have hconv_fourier : FourierTransform.fourier (G ⋆[ContinuousLinearMap.mul ℂ ℂ] R) =
      fun ξ : ℝ => ghat ξ * rhohat ξ := by
    funext ξ
    rw [Real.fourier_mul_convolution_eq hGint hRint ξ, hFG, hFR]
  have hinv_product : FourierTransformInv.fourierInv
      (fun ξ : ℝ => ghat ξ * rhohat ξ) = G ⋆[ContinuousLinearMap.mul ℂ ℂ] R := by
    rw [← hconv_fourier]
    apply hconv_cont.fourierInv_fourier_eq hconv_int
    rw [hconv_fourier]
    exact hprod_int
  have hfactor : (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) =
      fun ξ : ℝ => ghat ξ - ghat ξ * rhohat ξ := by
    funext ξ
    dsimp [ghat, rhohat]
    rw [diagonalSquareRootFrequency, aux_diagonalSquareRoot_frequency_factor hrsq]
    simp only [aux_sqrtGaussianFrequencyProfile, sqrtOneMinusGaussian]
    push_cast
    ring
  rw [hfactor]
  funext x
  rw [aux_diagonalSquareRoot_inverseFourier_sub ghat
    (fun ξ : ℝ => ghat ξ * rhohat ξ) hghat_int hprod_int x]
  change FourierTransformInv.fourierInv ghat x -
      FourierTransformInv.fourierInv (fun ξ : ℝ => ghat ξ * rhohat ξ) x =
        G x - (G ⋆[ContinuousLinearMap.mul ℂ ℂ] R) x
  have hGinv : FourierTransformInv.fourierInv ghat = G := by
    funext x
    dsimp [ghat, G]
    exact aux_diagonalSquareRoot_inverseGaussian_scaled σ x hσ
  rw [hGinv, hinv_product]
end Auto
