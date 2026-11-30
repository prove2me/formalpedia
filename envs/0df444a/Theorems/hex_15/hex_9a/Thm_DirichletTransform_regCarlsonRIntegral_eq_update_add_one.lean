-- Prove2me | Theorems.hex_15.hex_9a.Thm_DirichletTransform_regCarlsonRIntegral_eq_update_add_one
-- name    : DirichletTransform.regCarlsonRIntegral_eq_update_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:35.899315+00:00
-- url     : https://prove2.me/theorems/159a2800-3c49-50ec-baa8-3d9d97ea72ce
-- title:
--   Dirichlet Transform: reg Carlson RIntegral eq update add one
-- statement:
--   Carlson's third associated-function relation 5.9-5, equation (7), in regularized form.
--   No parameter is lowered, so the ordinary convergence hypothesis suffices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L147-L184
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L147-L184

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRIntegral_eq_update_add_one (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonRIntegral t b z =
      ((∑ j, b j) + t) * regCarlsonRIntegral t (addDirichletUnit b i) z -
        t * z i * regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z := by sorry
