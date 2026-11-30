-- Prove2me | Theorems.hex_45.hex_a6.Thm_DirichletTransform_hasDerivAt_regCarlsonRContinued_L
-- name    : DirichletTransform.hasDerivAt_regCarlsonRContinued_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:52.978837+00:00
-- url     : https://prove2.me/theorems/45a6e37c-4b58-5df9-9e5f-ed99f7503de1
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RContinued L
-- statement:
--   The derivative characterization holds at every complex Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L40-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L40-L44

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

theorem DirichletTransform.hasDerivAt_regCarlsonRContinued_L (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regCarlsonRContinued s z hz b)
      (regCarlsonLContinued t z hz b) t := by sorry
