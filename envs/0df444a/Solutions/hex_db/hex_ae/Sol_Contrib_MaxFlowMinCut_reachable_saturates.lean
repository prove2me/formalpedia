-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.reachable_saturates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:10.197566+00:00
-- url     : https://prove2.me/submissions/1b364d84-cfa3-40c8-836b-890252289445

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
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {Net : Network N} (F : Flow Net)
    {u v : N} (hu : u ∈ reachableSet F) (hv : v ∉ reachableSet F) :
    F.f u v = Net.cap u v := by
  have hnres : ¬ ResStep Net F u v := by
    intro hres
    apply hv
    rw [mem_reachableSet] at hu ⊢
    exact Relation.ReflTransGen.tail hu hres
  -- ¬ (0 < cap - f)  ⇒  cap ≤ f; with f ≤ cap ⇒ f = cap
  unfold ResStep at hnres
  have h1 : Net.cap u v - F.f u v ≤ 0 := not_lt.mp hnres
  have h2 : F.f u v ≤ Net.cap u v := F.capacitated u v
  linarith
end Contrib.MaxFlowMinCut
