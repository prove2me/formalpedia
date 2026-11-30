-- Prove2me | solution 1 for Auto.aux_initialSmoothing_fourier_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:23.506147+00:00
-- url     : https://prove2.me/submissions/5c2ba690-3cee-42e2-8322-7730620071a1

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_05.hex_12.Thm_Auto_aux_fourier_standardBump_eq_one_on
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (hsupport : aux_frequencyDiagonalBound D)
    (j : ℤ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (D.kernel j) xi *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (D.a (j - 1) * (xi 0 + xi 1)) =
      aux_planeFourier (D.kernel j) xi := by
  by_cases hzero : aux_planeFourier (D.kernel j) xi = 0
  · rw [hzero, zero_mul]
  have hmem : xi ∈ Function.support (aux_planeFourier (D.kernel j)) :=
    Function.mem_support.mpr hzero
  have hstrip := hsupport j hmem
  have ha : 0 < D.a (j - 1) := aux_spacedSequence_pos D.a_spaced _
  have hstrip' : |xi 0 + xi 1| ≤ (2 : ℝ)⁻¹ * (D.a (j - 1))⁻¹ := by
    simpa using hstrip
  have habs : |D.a (j - 1) * (xi 0 + xi 1)| ≤ (1 / 2 : ℝ) := by
    calc
      |D.a (j - 1) * (xi 0 + xi 1)| =
          D.a (j - 1) * |xi 0 + xi 1| := by rw [abs_mul, abs_of_pos ha]
      _ ≤ D.a (j - 1) * ((2 : ℝ)⁻¹ * (D.a (j - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hstrip' ha.le
      _ = (1 / 2 : ℝ) := by field_simp [ne_of_gt ha]
  have harg : D.a (j - 1) * (xi 0 + xi 1) ∈
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    abs_le.mp (by simpa [abs_of_nonneg] using habs)
  rw [aux_fourier_standardBump_eq_one_on _ harg, mul_one]
end Auto
