-- Prove2me | Theorems.hex_40.hex_7c.Thm_DirichletTransform_regCarlsonLContinued_three_node
-- name    : DirichletTransform.regCarlsonLContinued_three_node
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:50:49.0481+00:00
-- url     : https://prove2.me/theorems/407c0ce9-c60c-56ce-9f0d-fb04f6bfa94a
-- title:
--   Dirichlet Transform: reg Carlson LContinued three node
-- statement:
--   Equation (3.3), including coincident nodes and indices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L40-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L40-L47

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

theorem DirichletTransform.regCarlsonLContinued_three_node (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j k : ι) :
    (z i - z j) * regCarlsonLContinued t z hz (b - Pi.single k 1) +
      (z j - z k) * regCarlsonLContinued t z hz (b - Pi.single i 1) +
      (z k - z i) * regCarlsonLContinued t z hz (b - Pi.single j 1) = 0 := by sorry
