-- Prove2me | Theorems.hex_15.hex_4c.Thm_Contrib_MaxFlowMinCut_exists_nodup_chain
-- name    : Contrib.MaxFlowMinCut.exists_nodup_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:39.127368+00:00
-- url     : https://prove2.me/theorems/154c3ed6-4718-5a4f-a357-dad60997742e
-- title:
--   Max Flow Min Cut: exists nodup chain
-- statement:
--   From a reflexive-transitive-closure path between two DISTINCT points, extract a simple
--   (duplicate-free) chain list from `s` to `t`.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L129-L138
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L129-L138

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
open List

theorem Contrib.MaxFlowMinCut.exists_nodup_chain {α : Type*} {R : α → α → Prop} {s t : α}
    (h : Relation.ReflTransGen R s t) (_hst : s ≠ t) :
    ∃ l : List α, l.IsChain R ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup := by sorry
