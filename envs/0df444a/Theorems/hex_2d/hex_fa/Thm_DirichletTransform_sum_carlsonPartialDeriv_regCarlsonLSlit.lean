-- Prove2me | Theorems.hex_2d.hex_fa.Thm_DirichletTransform_sum_carlsonPartialDeriv_regCarlsonLSlit
-- name    : DirichletTransform.sum_carlsonPartialDeriv_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:33.434741+00:00
-- url     : https://prove2.me/theorems/2dfa825f-52db-5b0d-8338-780c273f8800
-- title:
--   Dirichlet Transform: sum carlson Partial Deriv reg Carlson LSlit
-- statement:
--   Equation (2.9), the translation differential-difference identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L123-L133
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L123-L133

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonPartialDeriv_regCarlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonLSlit t b) z =
      t * regCarlsonLSlit (t - 1) b z + regCarlsonRSlit (t - 1) b z := by sorry
