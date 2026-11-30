-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_iteratedDeriv_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:12.574601+00:00
-- url     : https://prove2.me/submissions/0f323297-445c-4688-8c24-4529c4d53fe9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0d.hex_28.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_zero
public import Theorems.hex_36.hex_02.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_support
public import Theorems.hex_6e.hex_1b.Thm_Auto_aux_standardBumpMultiplier_norm_le_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m : ℕ) (xi : ℝ) :
    ‖iteratedDeriv 0
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m 0 := by
  let P : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m
  let H : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  change ‖iteratedDeriv 0 (P * H) xi‖ ≤ C_standardBumpPropertiesTilde m 0
  rw [iteratedDeriv_zero]
  change ‖P xi * H xi‖ ≤ C_standardBumpPropertiesTilde m 0
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have hxab : |xi| ≤ 1 := abs_le.2 hxi
    have hP : ‖P xi‖ ≤ (2 : ℝ) ^ (3 * m) := by
      simpa only [P] using aux_standardBumpMultiplier_norm_le_zero m xi hxab
    have hH : ‖H xi‖ ≤ (2 : ℝ) ^ 0 := by
      simpa only [H, iteratedDeriv_zero] using
        aux_standardBump_fourier_iteratedDeriv_le_zero xi
    calc
      ‖P xi * H xi‖ = ‖P xi‖ * ‖H xi‖ := norm_mul _ _
      _ ≤ (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ 0 :=
        mul_le_mul hP hH (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (3 * m) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * m + 0 ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      _ = C_standardBumpPropertiesTilde m 0 := by
        norm_num [C_standardBumpPropertiesTilde]
  · have hH : H xi = 0 := by
      have hzero : iteratedDeriv 0 H xi = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        apply hxi
        simpa only [H] using
          aux_standardBump_fourier_iteratedDeriv_support 0 (subset_closure hmem)
      simpa only [iteratedDeriv_zero] using hzero
    rw [hH, mul_zero, norm_zero, C_standardBumpPropertiesTilde]
    positivity
end Auto
