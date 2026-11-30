-- Prove2me | Theorems.hex_29.hex_b2.Thm_DirichletTransform_carlsonSIntegral_eq_Gamma_mul_reg
-- name    : DirichletTransform.carlsonSIntegral_eq_Gamma_mul_reg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:32.432123+00:00
-- url     : https://prove2.me/theorems/29b25dd5-5653-5dd5-bebe-20ee474b07ef
-- title:
--   Dirichlet Transform: carlson SIntegral eq Gamma mul reg
-- statement:
--   The unregularized and regularized native `S` integrals differ by `Γ(∑ i, b i)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L85-L86
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L85-L86

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonSIntegral_eq_Gamma_mul_reg (b z : ι → ℂ) :
    carlsonSIntegral b z = Gamma (∑ i, b i) * regCarlsonSIntegral b z := by sorry
