-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.saturated_cut_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:16.352033+00:00
-- url     : https://prove2.me/submissions/c72620d2-bc53-41c6-b32e-12e78c92eb65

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
theorem _root_.solution {Net : Network N} (F : Flow Net) (S : Finset N)
    (hs : Net.s ∈ S) (ht : Net.t ∉ S)
    (hsat : ∀ u ∈ S, ∀ v ∉ S, F.f u v = Net.cap u v) :
    F.value = (⟨S, hs, ht⟩ : Cut Net).capacity := by
  rw [F.value_eq_flow_across ⟨S, hs, ht⟩]
  unfold Cut.capacity
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mem_sdiff] at hv
  exact hsat u hu v hv.2
end Contrib.MaxFlowMinCut
