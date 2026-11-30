-- Prove2me | Theorems.hex_24.hex_9c.Thm_DirichletTransform_regCarlsonLSlit_sub_dirichletUnit
-- name    : DirichletTransform.regCarlsonLSlit_sub_dirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:01.294217+00:00
-- url     : https://prove2.me/theorems/249cca12-ab16-5257-a31a-7e1f3c612c35
-- title:
--   Dirichlet Transform: reg Carlson LSlit sub dirichlet Unit
-- statement:
--   Equation (3.4) in parameter-lowered form. Regularization eliminates the
--   ordinary normalization's factor `c - 1`, so no exceptional parameter is excluded.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L134-L151
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L134-L151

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

theorem DirichletTransform.regCarlsonLSlit_sub_dirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonLSlit t (b - Pi.single i 1) z =
      ((∑ j, b j) + t - 1) * regCarlsonLSlit t b z -
        t * z i * regCarlsonLSlit (t - 1) b z +
        regCarlsonRSlit t b z - z i * regCarlsonRSlit (t - 1) b z := by sorry
