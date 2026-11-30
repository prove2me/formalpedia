-- Prove2me | solution 1 for Auto.aux_phiThree.norm_iteratedDeriv_factorA_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:15.7339+00:00
-- url     : https://prove2.me/submissions/dce73fd2-bdb5-4c76-baeb-96ccd4c8ff3e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_de.hex_61.Thm_Auto_aux_phiThree_icoC_fourier_deriv_bound
public import Theorems.hex_98.hex_3c.Thm_Auto_aux_phiThree_iteratedDeriv_factorA_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (q : ℕ) (hq : q ≠ 0) (x : ℝ) :
    ‖iteratedDeriv q (factorA k) x‖ ≤
      (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ q *
        ((2 * Real.pi) ^ q / (q + 1 : ℝ)) := by
  have hk : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have hmk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
  have hnormk : ‖(↑((2 : ℝ) ^ k) : ℂ)‖ = (2 : ℝ) ^ k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have hnorms : ‖((2 : ℝ) ^ (-k)) ^ q‖ = ((2 : ℝ) ^ (-k)) ^ q := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos hmk]
  calc
    ‖iteratedDeriv q (factorA k) x‖ =
        (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ q *
          ‖iteratedDeriv q (FourierTransform.fourier icoC) ((2 : ℝ) ^ (-k) * x)‖ := by
      rw [iteratedDeriv_factorA_eq k q hq x, norm_mul, norm_smul, hnormk, hnorms]
      ring
    _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ q *
          ((2 * Real.pi) ^ q / (q + 1 : ℝ)) := by
      gcongr
      exact icoC_fourier_deriv_bound q _
end Auto.aux_phiThree
