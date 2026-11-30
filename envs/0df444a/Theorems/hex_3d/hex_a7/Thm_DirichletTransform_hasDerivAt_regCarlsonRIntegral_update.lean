-- Prove2me | Theorems.hex_3d.hex_a7.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_update
-- name    : DirichletTransform.hasDerivAt_regCarlsonRIntegral_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:19:18.139045+00:00
-- url     : https://prove2.me/theorems/3da7f471-ac3a-5f93-bb70-f17230c72198
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RIntegral update
-- statement:
--   Carlson's first differentiation formula, Relation 5.9-6, equation (9), for the native
--   regularized `R` integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L82-L117
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L82-L117

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRIntegral_update
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    HasDerivAt (fun w ↦ regCarlsonRIntegral t b (Function.update z i w))
      (t * b i * regCarlsonRIntegral (t - 1)
        (addDirichletUnit b i) z) (z i) := by sorry
