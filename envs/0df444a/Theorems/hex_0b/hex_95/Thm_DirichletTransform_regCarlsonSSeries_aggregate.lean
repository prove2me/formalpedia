-- Prove2me | Theorems.hex_0b.hex_95.Thm_DirichletTransform_regCarlsonSSeries_aggregate
-- name    : DirichletTransform.regCarlsonSSeries_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:14:47.495075+00:00
-- url     : https://prove2.me/theorems/0b950375-ae06-50a2-9c5b-6f3a06da0c99
-- title:
--   Dirichlet Transform: reg Carlson SSeries aggregate
-- statement:
--   Equal-node aggregation for the entire regularized `S` function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L50-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L50-L55

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.regCarlsonSSeries_aggregate {q : ι → κ} (hq : Function.Surjective q)
    (z : κ → ℂ) (b : ι → ℂ) :
    regCarlsonSSeries (z ∘ q) b = regCarlsonSSeries z (stdSimplexAggregate q b) := by sorry
