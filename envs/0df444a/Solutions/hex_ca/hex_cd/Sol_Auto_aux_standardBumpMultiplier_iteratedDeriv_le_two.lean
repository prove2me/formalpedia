-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_iteratedDeriv_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:51.21026+00:00
-- url     : https://prove2.me/submissions/5159ee1f-0648-45d3-95ed-ef0e5dc6e993

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_fd.hex_9b.Thm_Auto_aux_norm_iteratedDeriv_standardBumpMultiplier_le
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_0d.hex_28.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_zero
public import Theorems.hex_75.hex_a2.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_one
public import Theorems.hex_42.hex_dc.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_two
public import Theorems.hex_36.hex_02.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_support
public import Theorems.hex_cf.hex_e7.Thm_Auto_aux_standardBumpMultiplier_contDiff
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
    ‖iteratedDeriv 2
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m 2 := by
  let P : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m
  let H : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  change ‖iteratedDeriv 2 (P * H) xi‖ ≤ C_standardBumpPropertiesTilde m 2
  by_cases hm : m = 0
  · subst m
    have hPone : P = fun _ : ℝ => (1 : ℂ) := by
      funext u
      simp [P]
    rw [hPone]
    have hPH : (fun _ : ℝ => (1 : ℂ)) * H = H := by
      funext u
      simp
    rw [hPH]
    convert aux_standardBump_fourier_iteratedDeriv_le_two xi using 1;
      norm_num [H, C_standardBumpPropertiesTilde]
  have hPcont : ContDiffAt ℝ 2 P xi := by
    apply (aux_standardBumpMultiplier_contDiff m).contDiffAt.of_le
    exact WithTop.coe_le_coe.mpr le_top
  have hHcont : ContDiffAt ℝ 2 H xi := by
    apply aux_standardBumpComplex_fourier_contDiff.contDiffAt.of_le
    exact WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_mul hPcont hHcont]
  norm_num [Finset.sum_range_succ]
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have hxab : |xi| ≤ 1 := abs_le.2 hxi
    have hP0 : ‖P xi‖ ≤ (2 : ℝ) ^ (3 * m) := by
      simpa only [P] using aux_standardBumpMultiplier_norm_le_zero m xi hxab
    have hP1 : ‖deriv P xi‖ ≤ (2 : ℝ) ^ (4 * m + 1 ^ 2) := by
      simpa only [P, iteratedDeriv_succ, iteratedDeriv_zero] using
        aux_norm_iteratedDeriv_standardBumpMultiplier_le m 1 xi hxab
    have hP2 : ‖iteratedDeriv 2 P xi‖ ≤ (2 : ℝ) ^ (4 * m + 2 ^ 2) := by
      simpa only [P] using aux_norm_iteratedDeriv_standardBumpMultiplier_le m 2 xi hxab
    have hH0 : ‖H xi‖ ≤ (2 : ℝ) ^ 0 := by
      simpa only [H, iteratedDeriv_zero] using
        aux_standardBump_fourier_iteratedDeriv_le_zero xi
    have hH1 : ‖deriv H xi‖ ≤ (2 : ℝ) ^ 7 := by
      simpa only [H, iteratedDeriv_succ, iteratedDeriv_zero] using
        aux_standardBump_fourier_iteratedDeriv_le_one xi
    have hH2 : ‖iteratedDeriv 2 H xi‖ ≤ (2 : ℝ) ^ 18 := by
      simpa only [H] using aux_standardBump_fourier_iteratedDeriv_le_two xi
    calc
      ‖P xi * iteratedDeriv 2 H xi + 2 * deriv P xi * deriv H xi +
          iteratedDeriv 2 P xi * H xi‖ ≤
          ‖P xi * iteratedDeriv 2 H xi‖ + ‖2 * deriv P xi * deriv H xi‖ +
            ‖iteratedDeriv 2 P xi * H xi‖ := by
        calc
          _ ≤ ‖P xi * iteratedDeriv 2 H xi + 2 * deriv P xi * deriv H xi‖ +
              ‖iteratedDeriv 2 P xi * H xi‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖P xi‖ * ‖iteratedDeriv 2 H xi‖ +
            2 * ‖deriv P xi‖ * ‖deriv H xi‖ +
            ‖iteratedDeriv 2 P xi‖ * ‖H xi‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        norm_num
      _ ≤ (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ 18 +
            2 * (2 : ℝ) ^ (4 * m + 1 ^ 2) * (2 : ℝ) ^ 7 +
            (2 : ℝ) ^ (4 * m + 2 ^ 2) * (2 : ℝ) ^ 0 := by
        gcongr
      _ ≤ C_standardBumpPropertiesTilde m 2 := by
        by_cases hmone : m = 1
        · subst m
          norm_num [C_standardBumpPropertiesTilde]
        · have hm2 : 2 ≤ m := by omega
          have hfirst : (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ 18 ≤
              (2 : ℝ) ^ (4 * m + 16) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hsecond : 2 * (2 : ℝ) ^ (4 * m + 1 ^ 2) * (2 : ℝ) ^ 7 ≤
              (2 : ℝ) ^ (4 * m + 16) := by
            calc
              2 * (2 : ℝ) ^ (4 * m + 1 ^ 2) * (2 : ℝ) ^ 7 =
                  ((2 : ℝ) ^ (4 * m + 1) * (2 : ℝ) ^ 7) * 2 := by
                    norm_num
                    ring
              _ = (2 : ℝ) ^ (4 * m + 1 + 7) * 2 := by rw [← pow_add]
              _ = (2 : ℝ) ^ (4 * m + 1 + 7) * (2 : ℝ) ^ 1 := by norm_num
              _ = (2 : ℝ) ^ (4 * m + 1 + 7 + 1) := by rw [← pow_add]
              _ ≤ (2 : ℝ) ^ (4 * m + 16) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
          have hthird : (2 : ℝ) ^ (4 * m + 2 ^ 2) * (2 : ℝ) ^ 0 ≤
              (2 : ℝ) ^ (4 * m + 16) := by
            norm_num
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            (2 : ℝ) ^ (3 * m) * (2 : ℝ) ^ 18 +
                2 * (2 : ℝ) ^ (4 * m + 1 ^ 2) * (2 : ℝ) ^ 7 +
                (2 : ℝ) ^ (4 * m + 2 ^ 2) * (2 : ℝ) ^ 0 ≤
                (2 : ℝ) ^ (4 * m + 16) + (2 : ℝ) ^ (4 * m + 16) +
                  (2 : ℝ) ^ (4 * m + 16) := by gcongr
            _ = 3 * (2 : ℝ) ^ (4 * m + 16) := by ring
            _ ≤ 4 * (2 : ℝ) ^ (4 * m + 16) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * m + 16)]
            _ = C_standardBumpPropertiesTilde m 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add,
                C_standardBumpPropertiesTilde]
              congr 1
              omega
  · have hH0 : H xi = 0 := by
      have hzero : iteratedDeriv 0 H xi = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        apply hxi
        simpa only [H] using
          aux_standardBump_fourier_iteratedDeriv_support 0 (subset_closure hmem)
      simpa only [iteratedDeriv_zero] using hzero
    have hH1 : deriv H xi = 0 := by
      have hzero : iteratedDeriv 1 H xi = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        apply hxi
        simpa only [H] using
          aux_standardBump_fourier_iteratedDeriv_support 1 (subset_closure hmem)
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hzero
    have hH2 : iteratedDeriv 2 H xi = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      apply hxi
      simpa only [H] using
        aux_standardBump_fourier_iteratedDeriv_support 2 (subset_closure hmem)
    simp only [hH0, hH1, hH2, mul_zero, add_zero, norm_zero]
    rw [C_standardBumpPropertiesTilde]
    positivity
end Auto
