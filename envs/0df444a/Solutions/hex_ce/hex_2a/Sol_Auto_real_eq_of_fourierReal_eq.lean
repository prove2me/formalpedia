-- Prove2me | solution 1 for Auto.real_eq_of_fourierReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:00.541479+00:00
-- url     : https://prove2.me/submissions/05d9946d-381c-4ba6-b128-ca0e8c6f2208

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g)
    (hfourierInt : Integrable (fun u => aux_fourierReal g u))
    (hfourier : ∀ u : ℝ, aux_fourierReal f u = aux_fourierReal g u) : f = g := by
  have hfint : Integrable (fun x : ℝ => (f x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hf).ofReal
  have hgint : Integrable (fun x : ℝ => (g x : ℂ)) :=
    (aux_memW0_integrable_of_addHaar hg).ofReal
  have hfc : Continuous (fun x : ℝ => (f x : ℂ)) :=
    Complex.continuous_ofReal.comp hf.1
  have hgc : Continuous (fun x : ℝ => (g x : ℂ)) :=
    Complex.continuous_ofReal.comp hg.1
  have hFG : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) =
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) := by
    funext u
    rw [← aux_fourierReal_eq_fourier f, ← aux_fourierReal_eq_fourier g]
    exact hfourier u
  have hGFourierInt : Integrable (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) := by
    apply hfourierInt.congr
    filter_upwards [] with u
    exact aux_fourierReal_eq_fourier g u
  have hFFourierInt : Integrable (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) := by
    rw [hFG]
    exact hGFourierInt
  have hinvF : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) = fun x => (f x : ℂ) :=
    hfc.fourierInv_fourier_eq hfint hFFourierInt
  have hinvG : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) = fun x => (g x : ℂ) :=
    hgc.fourierInv_fourier_eq hgint hGFourierInt
  have hfgC : (fun x : ℝ => (f x : ℂ)) = fun x => (g x : ℂ) := by
    calc
      (fun x : ℝ => (f x : ℂ)) = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) := hinvF.symm
      _ = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) := by rw [hFG]
      _ = fun x => (g x : ℂ) := hinvG
  funext x
  exact_mod_cast congrFun hfgC x
end Auto
