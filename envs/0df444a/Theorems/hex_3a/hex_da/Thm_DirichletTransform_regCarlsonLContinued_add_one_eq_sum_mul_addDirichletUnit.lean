-- Prove2me | Theorems.hex_3a.hex_da.Thm_DirichletTransform_regCarlsonLContinued_add_one_eq_sum_mul_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLContinued_add_one_eq_sum_mul_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:08.07091+00:00
-- url     : https://prove2.me/theorems/3ada1885-b5e0-5e87-9024-3d85d04427ac
-- title:
--   Dirichlet Transform: reg Carlson LContinued add one eq sum mul add Dirichlet Unit
-- statement:
--   Equation (3.2), after Gamma regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L41-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L41-L53

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_add_one_eq_sum_mul_addDirichletUnit
    (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued (t + 1) z hz b =
      ∑ i, b i * z i * regCarlsonLContinued t z hz (addDirichletUnit b i) := by sorry
