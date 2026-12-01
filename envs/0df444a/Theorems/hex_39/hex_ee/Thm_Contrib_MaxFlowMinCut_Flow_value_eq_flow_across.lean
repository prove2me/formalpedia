-- Prove2me | Theorems.hex_39.hex_ee.Thm_Contrib_MaxFlowMinCut_Flow_value_eq_flow_across
-- name    : Contrib.MaxFlowMinCut.Flow.value_eq_flow_across
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:38.276955+00:00
-- url     : https://prove2.me/theorems/39eea6ab-84f6-5ba3-88a3-762d677e19aa
-- title:
--   Flow: value eq flow across
-- statement:
--   The flow across a cut equals the value of the flow.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L421-L455
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L421-L455

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem Contrib.MaxFlowMinCut.Flow.value_eq_flow_across {Net : Network N} (F : Flow Net) (C : Cut Net) :
    F.value = ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by sorry
