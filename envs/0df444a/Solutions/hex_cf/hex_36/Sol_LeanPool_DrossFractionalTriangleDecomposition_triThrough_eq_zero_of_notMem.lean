-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triThrough_eq_zero_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:51.696693+00:00
-- url     : https://prove2.me/submissions/e9c0e62a-67f0-4ad1-8595-879090df7202

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_07.hex_18.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_subset_edgeFinset


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∉ G.edgeFinset) : triThrough G e = 0 := by
  rw [triThrough, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hmem
  exact he (triEdges_subset_edgeFinset G ht hmem)
end LeanPool.DrossFractionalTriangleDecomposition
