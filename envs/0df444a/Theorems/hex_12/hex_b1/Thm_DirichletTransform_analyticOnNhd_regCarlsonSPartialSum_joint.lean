-- Prove2me | Theorems.hex_12.hex_b1.Thm_DirichletTransform_analyticOnNhd_regCarlsonSPartialSum_joint
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSPartialSum_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:39.148881+00:00
-- url     : https://prove2.me/theorems/12b11129-501c-44eb-86a2-8ed0323cd05f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SPartial Sum joint
-- statement:
--   Carlson's finite exponential sums are jointly entire in parameters and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L59-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L59-L62

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonSPartialSum_joint (N : ℕ) :
    AnalyticOnNhd ℂ (fun q : Sum ι ι → ℂ =>
      regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i))) Set.univ := by sorry
