-- Prove2me | Theorems.hex_1c.hex_d4.Thm_DirichletTransform_regCarlsonRIntegral_eq_sum_update_add_one
-- name    : DirichletTransform.regCarlsonRIntegral_eq_sum_update_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:44.182108+00:00
-- url     : https://prove2.me/theorems/1cd48e5e-0e08-5fa1-ac3e-3406de77a1c3
-- title:
--   Dirichlet Transform: reg Carlson RIntegral eq sum update add one
-- statement:
--   Carlson's first associated-function relation 5.9-5, in regularized form.  Gamma
--   regularization absorbs Carlson's weights and leaves the coefficients `b i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L30-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L30-L39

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

theorem DirichletTransform.regCarlsonRIntegral_eq_sum_update_add_one (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRIntegral t b z =
      ∑ i, b i * regCarlsonRIntegral t (Function.update b i (b i + 1)) z := by sorry
