-- Prove2me | Theorems.hex_43.hex_d5.Thm_Real_integral_Icc_rpow_mul_one_sub_rpow
-- name    : Real.integral_Icc_rpow_mul_one_sub_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:14.311873+00:00
-- url     : https://prove2.me/theorems/43d55b8a-fa62-46b4-93a7-9a2f9655edd6
-- title:
--   Real: integral Icc rpow mul one sub rpow
-- statement:
--   The real Euler beta integral in set-integral form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L152-L177
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L152-L177

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real

theorem Real.integral_Icc_rpow_mul_one_sub_rpow
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (c - 1) = ProbabilityTheory.beta a c := by sorry
