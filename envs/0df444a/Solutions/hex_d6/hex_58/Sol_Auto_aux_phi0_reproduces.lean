-- Prove2me | solution 1 for Auto.aux_phi0_reproduces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:02.349588+00:00
-- url     : https://prove2.me/submissions/0e34b563-789f-4b4f-80e3-25038994aaa3

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_realConvolution (fun x : ℝ => b.phi0 x)
      (aux_realRescaled (1 / 4 : ℝ) (fun x : ℝ => b.phi0 x)) =
      fun x => b.phi0 x := by
  let phi : ℝ → ℂ := fun x => (b.phi0 x : ℂ)
  let psi : ℝ → ℂ := fun x =>
    (aux_realRescaled (1 / 4 : ℝ) (fun y : ℝ => b.phi0 y) x : ℂ)
  let G : ℝ → ℂ := phi ⋆[ContinuousLinearMap.mul ℂ ℂ] psi
  have hphi : Integrable phi := by
    change Integrable (fun x : ℝ => (b.phi0 x : ℂ))
    exact b.phi0.integrable.ofReal
  have hpsi : Integrable psi := by
    dsimp [psi, aux_realRescaled]
    convert ((b.phi0.integrable.comp_mul_left'
      (by norm_num : ((1 / 4 : ℝ)⁻¹) ≠ 0)).const_mul ((1 / 4 : ℝ)⁻¹)).ofReal using 1;
      norm_num
  have hG : Integrable G := hphi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hpsi
  have hphiC : Continuous phi := by
    exact Complex.ofRealCLM.continuous.comp b.phi0.continuous
  have hGCont : Continuous G := by
    refine BddAbove.continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℂ ℂ) ?_ hphiC hpsi
    refine ⟨SchwartzMap.seminorm ℝ 0 0 b.phi0, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [phi, Complex.norm_real, Real.norm_eq_abs] using
      SchwartzMap.norm_le_seminorm ℝ b.phi0 x
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hFourier_eq : FourierTransform.fourier G = FourierTransform.fourier phi := by
    funext xi
    rw [show G = phi ⋆[ContinuousLinearMap.mul ℂ ℂ] psi by rfl,
      Real.fourier_mul_convolution_eq hphi hpsi,
      show psi = fun x : ℝ =>
        (aux_realRescaled (1 / 4 : ℝ) (fun y : ℝ => b.phi0 y) x : ℂ) by rfl,
      aux_bumpBasic_rescale_fourier (1 / 4 : ℝ) (by norm_num)]
    by_cases hzero : FourierTransform.fourier phi xi = 0
    · rw [hzero]
      ring
    have hmem := hwin.2.2.1 (Function.mem_support.mpr hzero)
    have hone := hwin.2.2.2.1 ((1 / 4 : ℝ) * xi)
      (by constructor <;> nlinarith [hmem.1, hmem.2])
    dsimp [phi] at hmem hone ⊢
    rw [hone]
    ring
  have hphiFcont : Continuous (FourierTransform.fourier phi) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hphi
  have hphiFcompact : HasCompactSupport (FourierTransform.fourier phi) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    simpa [phi] using hwin.2.2.1
  have hphiFint : Integrable (FourierTransform.fourier phi) :=
    hphiFcont.integrable_of_hasCompactSupport hphiFcompact
  have hGFint : Integrable (FourierTransform.fourier G) := by
    rw [hFourier_eq]
    exact hphiFint
  funext x
  apply Complex.ofReal_injective
  rw [aux_smoothing_realConvolution_complex]
  change G x = phi x
  calc
    G x = FourierTransformInv.fourierInv (FourierTransform.fourier G) x :=
      congrFun (hGCont.fourierInv_fourier_eq hG hGFint).symm x
    _ = FourierTransformInv.fourierInv (FourierTransform.fourier phi) x := by rw [hFourier_eq]
    _ = phi x := congrFun (hphiC.fourierInv_fourier_eq hphi hphiFint) x
end Auto
