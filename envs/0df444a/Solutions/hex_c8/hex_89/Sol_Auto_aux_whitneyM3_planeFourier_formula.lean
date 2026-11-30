-- Prove2me | solution 1 for Auto.aux_whitneyM3_planeFourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:16:00.629827+00:00
-- url     : https://prove2.me/submissions/4e0f11a2-e805-4f8e-bd21-e4cff5d2a96f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_14.hex_5c.Thm_Auto_aux_planeFourier_sub_of_memW0
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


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
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (z : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
      aux_planeFourier K z -
        (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
          FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)) := by
  have hpT : MemW0 (tensorSquare p) := aux_memW0_tensorSquare p hp
  have hfT : MemW0 (tensorSquare f) := aux_memW0_tensorSquare f hf
  have h2fT : MemW0 (fun v => 2 * tensorSquare f v) :=
    aux_memW0_const_mul_nonneg hfT 2 (by norm_num)
  rw [aux_planeFourier_sub_of_memW0 _ _ hK (aux_memW0_sub h2fT hpT) z,
    aux_planeFourier_sub_of_memW0 _ _ h2fT hpT z,
    aux_planeFourier_const_mul,
    aux_planeFourier_tensorSquare, aux_planeFourier_tensorSquare]
  norm_num
end Auto
