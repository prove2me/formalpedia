-- Prove2me | solution 1 for Auto.aux_whitneyM3_support_of_formula_and_kills
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:53.011894+00:00
-- url     : https://prove2.me/submissions/0edbeb6b-e72d-46dc-bb7a-12191f846502

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e4.hex_37.Thm_Auto_aux_whitney_strip_from_coordinate_kill
public import Theorems.hex_f5.hex_c2.Thm_Auto_aux_whitneyM3_fourier_zero_of_coordinate_kill

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (K : RealPlane → ℝ) (p f : ℝ → ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hgap : (2 : ℝ) ^ 11 * s ≤ t)
    (hformula : ∀ z : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
        aux_planeFourier K z -
          (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)))
    (hKkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| → aux_planeFourier K z = 0)
    (hpkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| →
        FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z q) = 0)
    (hfkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| →
        FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z q) = 0) :
    Function.support (aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v))) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * s⁻¹} := by
  apply aux_whitney_strip_from_coordinate_kill _ hs ht hgap
  intro z q hz
  exact aux_whitneyM3_fourier_zero_of_coordinate_kill K p f
    z (hformula z) q (hKkill z q hz) (hpkill z q hz) (hfkill z q hz)
end Auto
