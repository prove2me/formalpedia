-- Prove2me | Theorems.hex_34.hex_3d.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonLIntegral
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonLIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:17.557799+00:00
-- url     : https://prove2.me/theorems/343dbbc6-18dd-5bad-9b81-c0129cdce401
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson LIntegral
-- statement:
--   Equation (3.5), in regularized form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L98-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L98-L108

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonLIntegral (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonLIntegral t b) z =
      b i * (t * regCarlsonLIntegral (t - 1) (addDirichletUnit b i) z +
        regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z) := by sorry
