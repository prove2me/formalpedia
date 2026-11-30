-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_decay_two_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:03.175291+00:00
-- url     : https://prove2.me/submissions/886a0610-2b8e-4a60-9e71-18bb3889a99c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_78.hex_6c.Thm_Auto_aux_thetaPrimitive_phi0_decay_three

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 := by
  rw [aux_thetaPrimitive_tilde_eq_interval]
  have hphi := aux_thetaPrimitive_phi0_decay_three b
  have hBnonneg : 0 ≤ bracketBump u := by
    rw [bracketBump]
    positivity
  have hpoint (z : ℝ) (hz : z ∈ Set.uIcc (u / 2) u) :
      |b.phi0 z| ≤ (2 : ℝ) ^ (3 + 2) * C_uniPair *
        (2 * bracketBump u) ^ 3 := by
    have hbr : bracketBump z ≤ 2 * bracketBump u :=
      aux_thetaPrimitive_bracket_le_two_of_abs_le_twice u z
        (aux_thetaPrimitive_abs_le_two_abs_of_mem_uIcc_half u z hz)
    have hbrpow : bracketBump z ^ 3 ≤ (2 * bracketBump u) ^ 3 :=
      pow_le_pow_left₀ (by rw [bracketBump]; positivity) hbr 3
    calc
      |b.phi0 z| ≤ (2 : ℝ) ^ (3 + 2) * C_uniPair * bracketBump z ^ 3 := hphi z
      _ ≤ (2 : ℝ) ^ (3 + 2) * C_uniPair * (2 * bracketBump u) ^ 3 :=
        mul_le_mul_of_nonneg_left hbrpow (by norm_num [C_uniPair])
  have hint :
      ‖∫ z : ℝ in u / 2..u, b.phi0 z‖ ≤
        ((2 : ℝ) ^ (3 + 2) * C_uniPair * (2 * bracketBump u) ^ 3) *
          |u - u / 2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    simpa only [Real.norm_eq_abs] using hpoint z (uIoc_subset_uIcc hz)
  have huB : |u| * bracketBump u ≤ 1 := by
    rw [bracketBump, show |u| * (1 + |u|)⁻¹ = |u| / (1 + |u|) by field_simp]
    have hden : 0 < 1 + |u| := by positivity
    exact (div_le_one₀ hden).2 (by linarith [abs_nonneg u])
  rw [← Real.norm_eq_abs] at hint
  calc
    ‖∫ z : ℝ in u / 2..u, b.phi0 z‖ ≤
        ((2 : ℝ) ^ (3 + 2) * C_uniPair * (2 * bracketBump u) ^ 3) *
          |u - u / 2| := hint
    _ = (2 : ℝ) ^ 7 * C_uniPair * (|u| * bracketBump u) *
        bracketBump u ^ 2 := by
      rw [show |u - u / 2| = |u| / 2 by
          rw [show u - u / 2 = u / 2 by ring, abs_div]
          norm_num,
        mul_pow]
      ring
    _ ≤ (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 := by
      have hcoeff : 0 ≤ (2 : ℝ) ^ 7 * C_uniPair := by norm_num [C_uniPair]
      have hpow : 0 ≤ bracketBump u ^ 2 := pow_nonneg hBnonneg _
      nlinarith [mul_nonneg hcoeff hpow]
    _ = (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 := by rfl
end Auto
