-- Prove2me | Theorems.hex_0a.hex_35.Thm_DirichletTransform_mul_carlsonPartialDeriv_add_mul_regCarlsonRIntegral
-- name    : DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:47.484362+00:00
-- url     : https://prove2.me/theorems/0a35a980-dfa8-5540-b41c-68864fafc425
-- title:
--   Dirichlet Transform: mul carlson Partial Deriv add mul reg Carlson RIntegral
-- statement:
--   Carlson's second differential relation 5.9-6, equation (10), in regularized form.
--   The first relation, equation (9), is `carlsonPartialDeriv_regCarlsonRIntegral`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L188-L195
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L188-L195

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

theorem DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRIntegral
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    z i * carlsonPartialDeriv i (regCarlsonRIntegral t b) z +
      b i * regCarlsonRIntegral t b z =
        b i * ((∑ j, b j) + t) * regCarlsonRIntegral t (addDirichletUnit b i) z := by sorry
