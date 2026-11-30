-- Prove2me | solution 1 for Auto.aux_phiFour_sum_scaled_translated_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:25.835706+00:00
-- url     : https://prove2.me/submissions/faeec6df-8457-4684-9e55-7d956e93eafa

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_ef.hex_88.Thm_Auto_aux_thetaPrimitive_fourier_complex_const_mul
public import Theorems.hex_b9.hex_63.Thm_Auto_aux_thetaPrimitive_fourier_add_of_integrable
public import Theorems.hex_4e.hex_98.Thm_Auto_aux_phiFour_fourier_translate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (c d a : ℝ) (f g : ℝ → ℝ) (s : Set ℝ)
    (hf : Integrable f) (hg : Integrable g)
    (hfs : Function.support
      (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) ⊆ s)
    (hgs : Function.support
      (FourierTransform.fourier (fun x : ℝ => (g x : ℂ))) ⊆ s) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => ((c * f (x - a) + d * g (x - a) : ℝ) : ℂ))) ⊆ s := by
  intro xi hmem
  by_contra hxi
  apply Function.mem_support.mp hmem
  rw [show (fun x : ℝ =>
      ((c * f (x - a) + d * g (x - a) : ℝ) : ℂ)) =
      fun x : ℝ => (c : ℂ) * (f (x - a) : ℂ) +
        (d : ℂ) * (g (x - a) : ℂ) by
          funext x
          push_cast
          ring,
    aux_thetaPrimitive_fourier_add_of_integrable
      (fun x : ℝ => (c : ℂ) * (f (x - a) : ℂ))
      (fun x : ℝ => (d : ℂ) * (g (x - a) : ℂ)) ?_ ?_ xi,
    aux_thetaPrimitive_fourier_complex_const_mul,
    aux_thetaPrimitive_fourier_complex_const_mul,
    aux_phiFour_fourier_translate (fun x : ℝ => (f x : ℂ)) a xi,
    aux_phiFour_fourier_translate (fun x : ℝ => (g x : ℂ)) a xi]
  · have hfzero : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi = 0 :=
      Function.notMem_support.mp (fun hx => hxi (hfs hx))
    have hgzero : FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi = 0 :=
      Function.notMem_support.mp (fun hx => hxi (hgs hx))
    rw [hfzero, hgzero]
    simp
  · exact ((hf.comp_sub_right a).ofReal.const_mul _)
  · exact ((hg.comp_sub_right a).ofReal.const_mul _)
end Auto
