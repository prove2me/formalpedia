-- Prove2me | solution 1 for Auto.constantIncreaseDataGaussianExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:59.451933+00:00
-- url     : https://prove2.me/submissions/3a9366b5-1f23-4c32-9570-a4ac4a6f42a1

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7b.hex_cb.Thm_Auto_aux_rhoKernelsReduction_lt_numeric
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_increaseDataGaussianExpansion < (123 / 128 : ℝ) * (2 : ℝ) ^ (91 : ℕ) := by
  have aux_exp_pi_lt_81 : Real.exp Real.pi < (81 : ℝ) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by
      convert Real.exp_nat_mul (1 : ℝ) 4 using 1; norm_num
    calc
      Real.exp Real.pi < Real.exp (4 : ℝ) := Real.exp_lt_exp.mpr hpi
      _ = (Real.exp 1) ^ (4 : ℕ) := hexp
      _ < (3 : ℝ) ^ (4 : ℕ) := by
        exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg _) (by norm_num)
      _ = 81 := by norm_num
  have hCG : C_gaussianDomination ^ (2 : ℕ) < (6561 : ℝ) := by
    calc
      C_gaussianDomination ^ (2 : ℕ) = Real.exp Real.pi * Real.exp Real.pi := by
        rw [C_gaussianDomination, pow_two]
      _ < (81 : ℝ) * 81 :=
        mul_self_lt_mul_self (Real.exp_nonneg _) aux_exp_pi_lt_81
      _ = 6561 := by norm_num
  have hrho := aux_rhoKernelsReduction_lt_numeric
  have hCGnonneg : 0 ≤ C_gaussianDomination ^ (2 : ℕ) := sq_nonneg _
  have hrhononneg : 0 ≤ C_rhoKernelsReduction := aux_reduction_Crho_nonneg
  unfold C_increaseDataGaussianExpansion C_increaseDataBracketDomination
  calc
    (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
        ((2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction) <
      (2 : ℝ) ^ (3 : ℕ) * (6561 : ℝ) *
        ((2 : ℝ) ^ (10 : ℕ) * (44114430494276321280 : ℝ)) := by
      gcongr
    _ < (123 / 128 : ℝ) * (2 : ℝ) ^ (91 : ℕ) := by norm_num
end Auto
