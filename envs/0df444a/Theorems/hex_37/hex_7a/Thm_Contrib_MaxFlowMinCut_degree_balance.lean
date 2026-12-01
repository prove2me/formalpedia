-- Prove2me | Theorems.hex_37.hex_7a.Thm_Contrib_MaxFlowMinCut_degree_balance
-- name    : Contrib.MaxFlowMinCut.degree_balance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:37.451303+00:00
-- url     : https://prove2.me/theorems/377a0cd8-9f4c-5398-ad7a-f590ec85b6a9
-- title:
--   Max Flow Min Cut: degree balance
-- statement:
--   Degree balance: along a duplicate-free list, every node has out-degree minus in-degree equal
--   to `1` at the head, `-1` at the last element, and `0` elsewhere.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L357-L375
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L357-L375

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

theorem Contrib.MaxFlowMinCut.degree_balance (l : List N) (hnd : l.Nodup) (u : N) :
    (∑ v, (if (u, v) ∈ pairs l then (1 : ℝ) else 0))
      - (∑ v, if (v, u) ∈ pairs l then (1 : ℝ) else 0)
    = (if l.head? = some u then (1 : ℝ) else 0) - (if l.getLast? = some u then (1 : ℝ) else 0) := by sorry
