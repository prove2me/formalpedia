-- Prove2me | solution 1 for Auto.aux_whitneyM3_fourier_zero_of_coordinate_kill
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:02.993449+00:00
-- url     : https://prove2.me/submissions/d3caa473-871c-467c-bd4c-5c3430cd5efd

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2))
    (hformula : aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
        aux_planeFourier K z -
          (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)))
    (q : Fin 2)
    (hKzero : aux_planeFourier K z = 0)
    (hpzero : FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z q) = 0)
    (hfzero : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z q) = 0) :
    aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z = 0 := by
  rw [hformula, hKzero]
  fin_cases q
  · have hp0 : FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) = 0 := by
      simpa using hpzero
    have hf0 : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) = 0 := by
      simpa using hfzero
    simp [hp0, hf0]
  · have hp1 : FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1) = 0 := by
      simpa using hpzero
    have hf1 : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1) = 0 := by
      simpa using hfzero
    simp [hp1, hf1]
end Auto
