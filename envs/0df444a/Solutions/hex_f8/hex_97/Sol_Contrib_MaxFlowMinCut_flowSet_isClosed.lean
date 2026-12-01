-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.flowSet_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:16.85025+00:00
-- url     : https://prove2.me/submissions/3a2b43e6-abc4-477f-86e0-d57049a09e21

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
theorem _root_.solution (Net : Network N) : IsClosed (FlowSet Net) := by
  unfold FlowSet
  have hskew : IsClosed {g : N → N → ℝ | ∀ u v, g u v = - g v u} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun u => ?_)
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun v => ?_)
    exact isClosed_eq (by continuity) (by continuity)
  have hcap : IsClosed {g : N → N → ℝ | ∀ u v, g u v ≤ Net.cap u v} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun u => ?_)
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun v => ?_)
    exact isClosed_le (by continuity) continuous_const
  have hcons : IsClosed {g : N → N → ℝ | ∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, g u v = 0} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun u => ?_)
    by_cases hu : u ≠ Net.s ∧ u ≠ Net.t
    · have : {g : N → N → ℝ | u ≠ Net.s → u ≠ Net.t → ∑ v, g u v = 0}
            = {g : N → N → ℝ | ∑ v, g u v = 0} := by
        ext g; simp [hu.1, hu.2]
      rw [this]
      refine isClosed_eq ?_ continuous_const
      exact continuous_finsetSum Finset.univ fun v _ =>
        (continuous_apply v).comp (continuous_apply u)
    · have : {g : N → N → ℝ | u ≠ Net.s → u ≠ Net.t → ∑ v, g u v = 0} = Set.univ := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h1 h2; exact absurd ⟨h1, h2⟩ hu
      rw [this]; exact isClosed_univ
  exact (hskew.inter (hcap.inter hcons))
end Contrib.MaxFlowMinCut
