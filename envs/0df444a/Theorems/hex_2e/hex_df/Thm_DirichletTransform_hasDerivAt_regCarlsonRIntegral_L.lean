-- Prove2me | Theorems.hex_2e.hex_df.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_L
-- name    : DirichletTransform.hasDerivAt_regCarlsonRIntegral_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:10.748146+00:00
-- url     : https://prove2.me/theorems/2edf44bf-22c1-5df8-959c-401a8854649a
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RIntegral L
-- statement:
--   Equation (1.2): differentiating the native R-integral inserts the logarithm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L41-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L41-L44

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRIntegral_L (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regCarlsonRIntegral s b z) (regCarlsonLIntegral t b z) t := by sorry
