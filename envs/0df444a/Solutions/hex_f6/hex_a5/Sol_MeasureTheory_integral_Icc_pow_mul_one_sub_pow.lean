-- Prove2me | solution 1 for MeasureTheory.integral_Icc_pow_mul_one_sub_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:30.700653+00:00
-- url     : https://prove2.me/submissions/bb7a2198-254f-4ce1-bbdc-4724be471ea4

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Theorems.hex_43.hex_d5.Thm_Real_integral_Icc_rpow_mul_one_sub_rpow

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution (a b : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      (Nat.factorial a * Nat.factorial b : ℝ) / Nat.factorial (a + b + 1) := by
  have h := Real.integral_Icc_rpow_mul_one_sub_rpow
    (a := (a : ℝ) + 1) (c := (b : ℝ) + 1) (by positivity) (by positivity)
  have hsum : (a : ℝ) + 1 + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  simpa only [add_sub_cancel_right, Real.rpow_natCast, ProbabilityTheory.beta,
    hsum, Real.Gamma_nat_eq_factorial] using h
end MeasureTheory
