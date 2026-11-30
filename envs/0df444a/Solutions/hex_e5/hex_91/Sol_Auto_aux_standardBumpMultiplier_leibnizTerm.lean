-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_leibnizTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:45.916708+00:00
-- url     : https://prove2.me/submissions/db159acf-ae83-4939-8ecf-92bcbd4bd2f0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_fd.hex_9b.Thm_Auto_aux_norm_iteratedDeriv_standardBumpMultiplier_le
public import Theorems.hex_1e.hex_10.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_highProfile
public import Theorems.hex_51.hex_d2.Thm_Auto_aux_standardBump_leibniz_exponent

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N i : ℕ) (hN : 3 ≤ N) (hi : i ≤ N)
    (xi : ℝ) (hxi : |xi| ≤ 1) :
    ‖(N.choose i : ℂ) *
        iteratedDeriv i
          (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) xi *
        iteratedDeriv (N - i)
          (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤
      (N.choose i : ℝ) * (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 4 * N) := by
  let P : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m
  let H : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  change ‖(N.choose i : ℂ) * iteratedDeriv i P xi * iteratedDeriv (N - i) H xi‖ ≤ _
  rw [norm_mul, norm_mul, norm_natCast]
  have hmult : ‖iteratedDeriv i P xi‖ ≤ (2 : ℝ) ^ (4 * m + i ^ 2) := by
    simpa only [P] using aux_norm_iteratedDeriv_standardBumpMultiplier_le m i xi hxi
  have hhat : ‖iteratedDeriv (N - i) H xi‖ ≤
      (2 : ℝ) ^ ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6) := by
    simpa only [H] using aux_standardBump_fourier_iteratedDeriv_le_highProfile (N - i) xi
  have hexp : 4 * m + i ^ 2 +
      ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6) ≤
      4 * m + 2 * N ^ 2 + 4 * N := by
    have hfull := aux_standardBump_leibniz_exponent m N i hN hi
    omega
  calc
    (N.choose i : ℝ) * ‖iteratedDeriv i P xi‖ * ‖iteratedDeriv (N - i) H xi‖ ≤
        (N.choose i : ℝ) * (2 : ℝ) ^ (4 * m + i ^ 2) *
          (2 : ℝ) ^ ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6) := by
      gcongr
    _ = (N.choose i : ℝ) * (2 : ℝ) ^
        (4 * m + i ^ 2 + ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6)) := by
      rw [mul_assoc, ← pow_add]
    _ ≤ (N.choose i : ℝ) * (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 4 * N) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hexp) (by positivity)
end Auto
