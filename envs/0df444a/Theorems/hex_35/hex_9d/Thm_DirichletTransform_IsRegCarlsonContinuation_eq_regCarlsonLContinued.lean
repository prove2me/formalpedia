-- Prove2me | Theorems.hex_35.hex_9d.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_regCarlsonLContinued
-- name    : DirichletTransform.IsRegCarlsonContinuation.eq_regCarlsonLContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:00.463767+00:00
-- url     : https://prove2.me/theorems/359da22b-494f-52d1-8777-06189b1e46b5
-- title:
--   Is Reg Carlson Continuation: eq reg Carlson LContinued
-- statement:
--   Any entire continuation of the native L-integral is the selected L-function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L99-L102
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L99-L102

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.eq_regCarlsonLContinued {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation (carlsonLKernel t) z G)
    (hz : z ∈ carlsonRVariableDomain) : G = regCarlsonLContinued t z hz := by sorry
