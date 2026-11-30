-- Prove2me | Theorems.hex_36.hex_15.Thm_DirichletTransform_regCarlsonSSeries_eq_tsum_regCarlsonR
-- name    : DirichletTransform.regCarlsonSSeries_eq_tsum_regCarlsonR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:25.083532+00:00
-- url     : https://prove2.me/theorems/3615ea05-7f7c-523b-8a47-833427c86fc4
-- title:
--   Dirichlet Transform: reg Carlson SSeries eq tsum reg Carlson R
-- statement:
--   Carlson's formula (6.3-5), exposing the regularized `S` continuation as the exponential
--   generating series of the regularized `R` polynomials.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L49-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L49-L52

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSSeries_eq_tsum_regCarlsonR (z b : ι → ℂ) :
    regCarlsonSSeries z b =
      ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b := by sorry
