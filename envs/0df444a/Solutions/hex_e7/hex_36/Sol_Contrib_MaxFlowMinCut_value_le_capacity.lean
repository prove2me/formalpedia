-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.value_le_capacity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:57.016992+00:00
-- url     : https://prove2.me/submissions/26eb2c05-1a85-449c-b055-923d37aba0e5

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
public import Theorems.hex_39.hex_ee.Thm_Contrib_MaxFlowMinCut_Flow_value_eq_flow_across

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {Net : Network N} (F : Flow Net) (C : Cut Net) :
    F.value ≤ C.capacity := by
  rw [F.value_eq_flow_across C]
  unfold Cut.capacity
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  exact F.capacitated u v
end Contrib.MaxFlowMinCut
