-- Prove2me | Theorems.hex_2f.hex_95.Thm_DirichletTransform_exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters
-- name    : DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:15.717371+00:00
-- url     : https://prove2.me/theorems/2f9586f0-9eab-5d19-b6d0-59f278f5330a
-- title:
--   Dirichlet Transform: exists summable norm reg Carlson R div factorial on compact parameters
-- statement:
--   On compact parameter sets the exponential generating terms have a summable majorant.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L193-L199
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L193-L199

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters
    (z : ι → ℂ) {K : Set (ι → ℂ)} (hK : IsCompact K) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K →
      ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ ≤ M n := by sorry
