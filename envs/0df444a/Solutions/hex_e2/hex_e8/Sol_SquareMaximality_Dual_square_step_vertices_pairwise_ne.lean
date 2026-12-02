-- Prove2me | solution 1 for SquareMaximality.Dual.square_step_vertices_pairwise_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:06.404888+00:00
-- url     : https://prove2.me/submissions/9aa2c6e7-49d8-421a-92a5-643bc2a2c5b6

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_55.hex_6d.Thm_SquareMaximality_Dual_unitSquareSWVertex_coord
import Theorems.hex_e4.hex_a9.Thm_SquareMaximality_Dual_unitSquareNECornerVertex_coord

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ ≠
        unitSquareSWVertex hsquare) ∧
      ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ ≠
        unitSquareNECornerVertex hsquare) ∧
      unitSquareSWVertex hsquare ≠ unitSquareNECornerVertex hsquare := by
  constructor
  · intro heq
    have hc := congrArg coord heq
    rw [hcoord, unitSquareSWVertex_coord] at hc
    have hx := congrArg Prod.fst hc
    omega
  constructor
  · intro heq
    have hc := congrArg coord heq
    rw [hcoord, unitSquareNECornerVertex_coord] at hc
    have hy := congrArg Prod.snd hc
    omega
  · intro heq
    have hc := congrArg coord heq
    rw [unitSquareSWVertex_coord, unitSquareNECornerVertex_coord] at hc
    have hy := congrArg Prod.snd hc
    omega
end SquareMaximality.Dual
