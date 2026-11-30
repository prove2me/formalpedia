-- Prove2me | Theorems.hex_03.hex_b1.Thm_DirichletTransform_regCarlsonSIntegral_zero
-- name    : DirichletTransform.regCarlsonSIntegral_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:23:49.31805+00:00
-- url     : https://prove2.me/theorems/03b129dd-601a-556d-8693-88bd5ca3a6c7
-- title:
--   Dirichlet Transform: reg Carlson SIntegral zero
-- statement:
--   At the zero variable vector, the native regularized `S` integral is the reciprocal Gamma
--   factor on the ordinary convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L57-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L57-L60

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSIntegral_zero {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonSIntegral b (fun _ ↦ 0) = 1 / Gamma (∑ i, b i) := by sorry
