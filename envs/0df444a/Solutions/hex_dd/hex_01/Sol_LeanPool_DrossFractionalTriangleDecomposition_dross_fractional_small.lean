-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:37.225807+00:00
-- url     : https://prove2.me/submissions/5ec10fb1-428f-4475-9971-004bd5e3421a

module
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Definitions.hex_4a.hex_63.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_SmallCase
public import Theorems.hex_c8.hex_4a.Thm_LeanPool_DrossFractionalTriangleDecomposition_complete_fractional
public import Theorems.hex_1b.hex_cd.Thm_LeanPool_DrossFractionalTriangleDecomposition_degree_le_card_sub_one


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree)
    (hlt : Fintype.card V < 20) : FractionalTriangleDecomp G := by
  by_cases hV : Fintype.card V = 0
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
    intro e _
    rcases e with ⟨u, _⟩
    exact False.elim (hEmpty.false u)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV)
  have hbound : G.minDegree ≤ Fintype.card V - 1 :=
    (G.minDegree_le_degree v).trans (degree_le_card_sub_one G v)
  have hcard : 10 ≤ Fintype.card V := by omega
  have hmin : G.minDegree = Fintype.card V - 1 := by omega
  exact complete_fractional G hmin (by omega)
end LeanPool.DrossFractionalTriangleDecomposition
