-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.complete_fractional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:09.308851+00:00
-- url     : https://prove2.me/submissions/ce1b22a1-a20d-4705-b660-2019b60f0352

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Theorems.hex_73.hex_05.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_of_minDegree_eq_card_sub_one
public import Theorems.hex_c4.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_fractional_of_constant_triThrough


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1) (hcard : 3 ≤ Fintype.card V) :
    FractionalTriangleDecomp G := by
  have hT : 0 < Fintype.card V - 2 := by omega
  exact fractional_of_constant_triThrough G (Fintype.card V - 2) hT
    (fun e he => triThrough_of_minDegree_eq_card_sub_one G hmin he)
end LeanPool.DrossFractionalTriangleDecomposition
