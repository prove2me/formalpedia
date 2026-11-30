-- Prove2me | Theorems.hex_3e.hex_1b.Thm_DirichletTransform_regCarlsonLSlit_add_one_eq_sum_mul_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLSlit_add_one_eq_sum_mul_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:14.533262+00:00
-- url     : https://prove2.me/theorems/3e1b218f-b4e5-5f43-9d41-0ea0288dd217
-- title:
--   Dirichlet Transform: reg Carlson LSlit add one eq sum mul add Dirichlet Unit
-- statement:
--   Equation (3.2) on slit-plane nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L36-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L36-L47

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_add_one_eq_sum_mul_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit (t + 1) b z =
      ∑ i, b i * z i * regCarlsonLSlit t (addDirichletUnit b i) z := by sorry
