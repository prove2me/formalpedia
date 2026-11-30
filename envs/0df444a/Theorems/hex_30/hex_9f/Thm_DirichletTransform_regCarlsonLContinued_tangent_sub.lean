-- Prove2me | Theorems.hex_30.hex_9f.Thm_DirichletTransform_regCarlsonLContinued_tangent_sub
-- name    : DirichletTransform.regCarlsonLContinued_tangent_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:51:03.7137+00:00
-- url     : https://prove2.me/theorems/309f9f27-e071-5d91-9358-b6c7613d55db
-- title:
--   Dirichlet Transform: reg Carlson LContinued tangent sub
-- statement:
--   Equation (3.7), in pole-free regularized form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L50-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L50-L58

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_tangent_sub (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonLContinued (t - 1) z hz b +
      regCarlsonRContinued (t - 1) z hz b) =
        regCarlsonLContinued t z hz (b - Pi.single j 1) -
          regCarlsonLContinued t z hz (b - Pi.single i 1) := by sorry
