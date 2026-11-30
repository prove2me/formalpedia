-- Prove2me | Theorems.hex_42.hex_0c.Thm_DirichletTransform_regCarlsonLContinued_aggregate
-- name    : DirichletTransform.regCarlsonLContinued_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:16.092622+00:00
-- url     : https://prove2.me/theorems/420c0b23-bd25-52a1-8fbe-896c2ef62277
-- title:
--   Dirichlet Transform: reg Carlson LContinued aggregate
-- statement:
--   Equation (2.4): equal nodes may be aggregated by any surjective partition.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L28-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L28-L36

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_aggregate {κ : Type*} [Fintype κ]
    {q : ι → κ} (hq : Function.Surjective q) (t : ℂ)
    {z : κ → ℂ} (hz : z ∈ carlsonRVariableDomain) (b : ι → ℂ) :
    regCarlsonLContinued t (z ∘ q) (fun i => hz (q i)) b =
      regCarlsonLContinued t z hz (stdSimplexAggregate q b) := by sorry
