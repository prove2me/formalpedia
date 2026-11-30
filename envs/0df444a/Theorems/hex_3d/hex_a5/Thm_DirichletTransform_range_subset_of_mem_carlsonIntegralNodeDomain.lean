-- Prove2me | Theorems.hex_3d.hex_a5.Thm_DirichletTransform_range_subset_of_mem_carlsonIntegralNodeDomain
-- name    : DirichletTransform.range_subset_of_mem_carlsonIntegralNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:20:57.540257+00:00
-- url     : https://prove2.me/theorems/3da5493e-e795-4657-a7f0-1da588d97376
-- title:
--   Dirichlet Transform: range subset of mem carlson Integral Node Domain
-- statement:
--   Each individual node lies in the scalar domain whenever the whole hull does.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L42-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L42-L44

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.range_subset_of_mem_carlsonIntegralNodeDomain {D : Set ℂ} {z : ι → ℂ}
    (hz : z ∈ carlsonIntegralNodeDomain D) : Set.range z ⊆ D := by sorry
