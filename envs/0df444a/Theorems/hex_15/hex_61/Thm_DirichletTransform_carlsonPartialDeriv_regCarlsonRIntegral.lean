-- Prove2me | Theorems.hex_15.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRIntegral
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:54.804387+00:00
-- url     : https://prove2.me/theorems/1561ff04-730e-51be-929b-bfc98bca522d
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson RIntegral
-- statement:
--   Coordinate form of Carlson's first differentiation formula, Relation 5.9-6, equation (9).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L120-L126
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L120-L126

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

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonRIntegral
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonRIntegral t b) z =
      t * b i * regCarlsonRIntegral (t - 1) (addDirichletUnit b i) z := by sorry
