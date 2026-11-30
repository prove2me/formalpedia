-- Prove2me | Theorems.hex_1f.hex_ab.Thm_SeveralComplexVariables_continuous_holomorphicPartialDeriv
-- name    : SeveralComplexVariables.continuous_holomorphicPartialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:31.808339+00:00
-- url     : https://prove2.me/theorems/1fab6a3b-aeed-5477-8091-18a5ea088b82
-- title:
--   Several Complex Variables: continuous holomorphic Partial Deriv
-- statement:
--   Coordinate differentiation is continuous for the compact-open topology.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L132-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L132-L144

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem SeveralComplexVariables.continuous_holomorphicPartialDeriv (U : TopologicalSpace.Opens (ι → ℂ)) (i : ι) :
    Continuous (holomorphicPartialDeriv (F := F) U i) := by sorry
