-- Prove2me | Theorems.hex_33.hex_ac.Thm_Contrib_MaxFlowMinCut_mem_pairs_iff
-- name    : Contrib.MaxFlowMinCut.mem_pairs_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:56.871063+00:00
-- url     : https://prove2.me/theorems/33ac046a-eed6-5e14-b292-bbac0d0f6801
-- title:
--   Max Flow Min Cut: mem pairs iff
-- statement:
--   Membership in `pairs` means the two nodes are consecutive.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L171-L174
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L171-L174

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
omit [Fintype N]

theorem Contrib.MaxFlowMinCut.mem_pairs_iff (l : List N) {u v : N} :
    (u, v) ∈ pairs l ↔ (u, v) ∈ l.zip l.tail := by sorry
