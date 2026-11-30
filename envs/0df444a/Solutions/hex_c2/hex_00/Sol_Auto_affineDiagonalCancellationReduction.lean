-- Prove2me | solution 1 for Auto.affineDiagonalCancellationReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:11.881469+00:00
-- url     : https://prove2.me/submissions/447bf0e3-33b3-4f71-b954-9a6bac232061

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_9b.hex_30.Thm_Auto_aux_fourierReal_diagonalSlice
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) (x : ℝ) :
    ∫ q : ℝ, M (x + q, q) = 0 := by
  let L : ℝ → ℝ := fun u => ∫ p : ℝ, M (u + p, p)
  have hS : MemW0 (fun q : RealPlane => M (aux_diagonalShear q)) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hM
      aux_diagonalShear
  have hL : MemW0 L := by
    have hslice := Auto.aux_memW0_integral_slice_of_addHaar hS
    have hslice_eq :
        (fun u : ℝ => ∫ v : ℝ, M (aux_diagonalShear (u, v))) = L := by
      funext u
      dsimp [L, aux_diagonalShear]
    rw [hslice_eq] at hslice
    exact hslice
  have hLInt : Integrable (fun u : ℝ => (L u : ℂ)) :=
    (Auto.aux_memW0_integrable_of_addHaar hL).ofReal
  have hLCont : Continuous (fun u : ℝ => (L u : ℂ)) :=
    Complex.continuous_ofReal.comp hL.1
  have hFourierZero (ξ : ℝ) :
      FourierTransform.fourier (fun u : ℝ => (L u : ℂ)) ξ = 0 := by
    rw [← aux_fourierReal_eq_fourier]
    change aux_fourierReal (fun u : ℝ => ∫ p : ℝ, M (u + p, p)) ξ = 0
    rw [aux_fourierReal_diagonalSlice M hM]
    exact hcancel ξ
  have hFourierInt : Integrable (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) := by
    apply (integrable_zero ℝ ℂ volume).congr
    filter_upwards [] with ξ
    exact (hFourierZero ξ).symm
  have hinv : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) =
      fun u : ℝ => (L u : ℂ) :=
    hLCont.fourierInv_fourier_eq hLInt hFourierInt
  have hzeroC : (L x : ℂ) = 0 := by
    calc
      (L x : ℂ) = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) x :=
        (congrFun hinv x).symm
      _ = FourierTransformInv.fourierInv (0 : ℝ → ℂ) x := by
        change VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ)
            (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) x =
          VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) 0 x
        apply congrFun
        apply VectorFourier.fourierIntegral_congr_ae 𝐞 volume (-innerₗ ℝ)
        filter_upwards [] with ξ
        exact hFourierZero ξ
      _ = 0 := by
        change VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) (0 : ℝ → ℂ) x = 0
        unfold VectorFourier.fourierIntegral
        simp
  have hzero : L x = 0 := by
    exact_mod_cast hzeroC
  simpa [L] using hzero
end Auto
