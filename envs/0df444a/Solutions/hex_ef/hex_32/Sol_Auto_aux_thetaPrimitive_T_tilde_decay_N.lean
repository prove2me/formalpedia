-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_T_tilde_decay_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:07.152313+00:00
-- url     : https://prove2.me/submissions/e95db699-193a-4d41-b19c-aca38b2ee833

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_97.hex_89.Thm_Auto_thetaDecay
public import Theorems.hex_e2.hex_6b.Thm_Auto_aux_thetaPrimitive_tilde_decay_two_sharp
public import Theorems.hex_77.hex_8b.Thm_Auto_aux_thetaPrimitive_T_tilde_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) (u : ℝ) :
    |aux_sd_T (windowBasedBumpFunctions.thetaTilde b) u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by
  have hN : N = 2 := by
    simp only [N_uniPair] at hN_uni
    omega
  subst N
  rw [aux_thetaPrimitive_T_tilde_eq]
  have htilde := aux_thetaPrimitive_tilde_decay_two_sharp b u
  have htheta := thetaDecay b 3 (by omega) (by omega) u
  have hB : 0 ≤ bracketBump u := by rw [bracketBump]; positivity
  have hxB : |u| * bracketBump u ≤ 1 := by
    rw [bracketBump,
      show |u| * (1 + |u|)⁻¹ = |u| / (1 + |u|) by field_simp]
    exact (div_le_one₀ (by positivity)).2 (by linarith [abs_nonneg u])
  calc
    |windowBasedBumpFunctions.thetaTilde b u +
        u * windowBasedBumpFunctions.theta b u| ≤
      |windowBasedBumpFunctions.thetaTilde b u| +
      |u * windowBasedBumpFunctions.theta b u| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ 7 * C_uniPair * bracketBump u ^ 2 +
        |u| * (C_thetaDecay 3 * bracketBump u ^ 3) := by
      rw [abs_mul]
      gcongr
    _ = ((2 : ℝ) ^ 7 + (2 : ℝ) ^ 8 * (|u| * bracketBump u)) *
        C_uniPair * bracketBump u ^ 2 := by
      rw [C_thetaDecay]
      ring
    _ ≤ ((2 : ℝ) ^ 7 + (2 : ℝ) ^ 8) * C_uniPair * bracketBump u ^ 2 := by
      have hC : 0 ≤ C_uniPair := by norm_num [C_uniPair]
      have hB2 : 0 ≤ bracketBump u ^ 2 := pow_nonneg hB _
      nlinarith [mul_nonneg hC hB2]
    _ ≤ C_thetaPrimitive 2 * bracketBump u ^ 2 := by
      rw [C_thetaPrimitive]
      have hB2 : 0 ≤ bracketBump u ^ 2 := pow_nonneg hB _
      gcongr <;> norm_num [C_uniPair]
end Auto
